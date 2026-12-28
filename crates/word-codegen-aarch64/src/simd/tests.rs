use super::*;
use crate::macho64::{wrap_macho64_arm64_object, ApplePlatform};
use std::process::Command;

fn compile(source: &str) -> IrModule {
    let tokens = word_parse::lexer::tokenize(source).unwrap();
    let program = word_parse::parser::Parser::new(tokens)
        .parse_program()
        .unwrap();
    compile_to_ir(
        &program,
        LowerOptions {
            keep_pub_exports: true,
        },
    )
    .unwrap()
}

fn native(module: &IrModule, driver: &str) {
    word_ir::verify_module(module).unwrap();
    for func in &module.functions {
        assert!(
            word_ir::simd::plans(func).iter().any(Option::is_some),
            "{} failed to vectorize\n{}",
            func.name,
            word_ir::format_module(module)
        );
    }
    run_native(module, driver);
}

fn run_native(module: &IrModule, driver: &str) {
    let artifact = compile_ir_to_object_artifact(module).unwrap();
    let object = wrap_macho64_arm64_object(&artifact, ApplePlatform::MacOS).unwrap();
    let base = std::env::temp_dir().join(format!(
        "word_vector_{}_{}",
        std::process::id(),
        module.functions.len()
    ));
    std::fs::create_dir_all(&base).unwrap();
    let (src, obj, exe) = (base.join("test.c"), base.join("word.o"), base.join("run"));
    std::fs::write(&src, driver).unwrap();
    std::fs::write(&obj, object).unwrap();
    let build = Command::new("cc")
        .args([&src, &obj])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let run = Command::new(&exe).output().unwrap();
    assert!(run.status.success(), "{:?}", run);
    std::fs::remove_dir_all(base).unwrap();
}

#[test]
fn reductions_preserve_tails_predicates_and_order() {
    let mut src = String::new();
    for (name, ty, key, ret, init, body) in [
        (
            "sum_bytes",
            "u8",
            "i64",
            "i64",
            "key",
            "acc = wrapping_add(acc, s[i] as i64)",
        ),
        (
            "sum_signed",
            "i32",
            "i64",
            "i64",
            "key",
            "acc = wrapping_add(acc, s[i] as i64)",
        ),
        (
            "sum_words",
            "i64",
            "i64",
            "i64",
            "key",
            "acc = wrapping_add(acc, s[i])",
        ),
        ("sum_fp", "f64", "f64", "f64", "key", "acc = acc + s[i]"),
        (
            "tally",
            "i32",
            "i32",
            "i64",
            "0",
            "if s[i] > key { acc = acc + 1 }",
        ),
        (
            "tally_bytes",
            "u8",
            "u8",
            "i64",
            "0",
            "if s[i] <= key { acc = wrapping_add(acc, 1) }",
        ),
        (
            "tally_words",
            "i64",
            "i64",
            "i64",
            "0",
            "if s[i] != key { acc = wrapping_add(acc, 1) }",
        ),
        (
            "tally_fp",
            "f64",
            "f64",
            "i64",
            "0",
            "if s[i] < key { acc = wrapping_add(acc, 1) }",
        ),
        (
            "filtered",
            "i32",
            "i32",
            "i64",
            "0",
            "let v = s[i] if v >= key { acc = wrapping_add(acc, v as i64) }",
        ),
    ] {
        src.push_str(&format!(
            r#"pub extern "C" fn {name}(view s: Slice<{ty}>, key: {key}) -> {ret} {{
        let acc: {ret} = {init}
        let i: i64 = 0
        while i < slice.len(s) inv i >= 0 dec slice.len(s) - i {{
            {body}
            i = i + 1
        }}
        ret acc
        }}
        "#
        ));
    }
    native(
        &compile(&src),
        r#"
#include <stdint.h>
#include <math.h>
uint64_t sum_bytes(uint8_t*,int64_t,int64_t);
uint64_t sum_signed(int32_t*,int64_t,int64_t);
uint64_t sum_words(int64_t*,int64_t,int64_t);
double sum_fp(double*,int64_t,double);
int64_t tally(int32_t*,int64_t,int32_t);
int64_t tally_bytes(uint8_t*,int64_t,uint8_t);
int64_t tally_words(int64_t*,int64_t,int64_t);
int64_t tally_fp(double*,int64_t,double);
int64_t filtered(int32_t*,int64_t,int32_t);
int main(void){
    uint8_t b[101];
    int32_t x[101];
    int64_t y[101];
    double z[101];
    double v[]={1e30,1,-1e30,0.5,-0.25,-0.0};
    for(int i=0;i<101;i++){
        b[i]=i*47;
        x[i]=i*1215752197u;
        y[i]=i%3?INT64_MAX-i:-3;
        z[i]=v[i%6];
    }
    for(int n=-2;n<100;n++){
        uint64_t a=-13,c=-13,d=-13;
        int64_t e=0,f=0,g=0,h=0,j=0;
        double t=-0.5;
        for(int i=1;i<=n;i++){
            a+=b[i]; c+=x[i]; d+=y[i]; t+=z[i];
            e+=x[i]>-222; f+=b[i]<=129; g+=y[i]!=-3; h+=z[i]<0.1;
            if(x[i]>=-222) j+=x[i];
        }
        if(sum_bytes(b+1,n,-13)!=a) return 1;
        if(sum_signed(x+1,n,-13)!=c) return 2;
        if(sum_words(y+1,n,-13)!=d) return 3;
        if(sum_fp(z+1,n,-0.5)!=t) return 4;
        if(tally(x+1,n,-222)!=e) return 5;
        if(tally_bytes(b+1,n,129)!=f) return 6;
        if(tally_words(y+1,n,-3)!=g) return 7;
        if(tally_fp(z+1,n,0.1)!=h) return 8;
        if(filtered(x+1,n,-222)!=j) return 9;
    }
    z[0]=NAN; z[1]=-3;
    if(tally_fp(z,2,0.0)!=1 || !isnan(sum_fp(z,2,0.0))) return 10;
    return 0;
}
"#,
    );
}

#[test]
fn map_observes_overlapping_inputs_and_partial_vectors() {
    let mut source = String::new();
    for (name, ty, expr) in [
        ("map64", "i64", "wrapping_add(src[i], k)"),
        ("map32", "i32", "src[i] ^ k"),
        ("map8", "u8", "src[i] | k"),
        ("mapf", "f64", "src[i] * k"),
    ] {
        source.push_str(&format!(r#"pub fn {name}(view src: Slice<{ty}>, dst: Slice<{ty}>, k: {ty}) -> i64 eff {{ mem }} {{
        let i: i64 = 0
        while i < slice.len(src) inv i >= 0 dec slice.len(src) - i {{
            dst[i] = {expr}
            i = i + 1
        }}
        ret i
        }}
        "#));
    }
    native(
        &compile(&source),
        r#"
#include <stdint.h>
#include <string.h>
int64_t map64(uint64_t*,int64_t,uint64_t*,int64_t,int64_t);
int64_t map32(int32_t*,int64_t,int32_t*,int64_t,int32_t);
int64_t map8(uint8_t*,int64_t,uint8_t*,int64_t,uint8_t);
int64_t mapf(double*,int64_t,double*,int64_t,double);
int main(void){
    for(int n=-1;n<=77;n++){
        for(int d=-3;d<=19;d++){
            uint64_t a[100],ea[100];
            int32_t b[100],eb[100];
            uint8_t c[100],ec[100];
            double f[100],ef[100];
            for(int i=0;i<100;i++){
                ea[i]=a[i]=UINT64_MAX-i;
                eb[i]=b[i]=i-41;
                ec[i]=c[i]=i*11;
                ef[i]=f[i]=i*0.5-3;
            }
            for(int i=3;i<n+3;i++){
                ea[i+d]=ea[i]+13;
                eb[i+d]=eb[i]^(-77);
                ec[i+d]=ec[i]|121;
                ef[i+d]=ef[i]*-1.25;
            }
            if(map64(a+3,n,a+3+d,n,13)!=(n<0?0:n) || memcmp(a,ea,sizeof a))return 1;
            if(map32(b+3,n,b+3+d,n,-77)!=(n<0?0:n) || memcmp(b,eb,sizeof b))return 2;
            if(map8(c+3,n,c+3+d,n,121)!=(n<0?0:n) || memcmp(c,ec,sizeof c))return 3;
            if(mapf(f+3,n,f+3+d,n,-1.25)!=(n<0?0:n) || memcmp(f,ef,sizeof f))return 4;
        }
    }
    return 0;
}
"#,
    );
}

#[test]
fn updates_preserve_overlap_operand_order_and_tails() {
    let mut module = compile(
        r#"
        pub fn update(view src: Slice<f64>, dst: Slice<f64>, k: f64, start: i64) -> i64 eff { mem } {
            let i = start
            while i < slice.len(src) inv i >= 0 dec slice.len(src) - i {
                dst[i] = dst[i] + k * src[i]
                i = i + 1
            }
            ret i
        }
        pub fn offset(view src: Slice<f64>, dst: Slice<f64>, k: f64, row: i64, n: i64) -> i64 eff { mem } {
            let i: i64 = 0
            while i < n inv i >= 0 dec n - i {
                dst[i] = dst[i] - (src[row * n + i] / k)
                i = i + 1
            }
            ret i
        }
    "#,
    );
    let offset = module
        .functions
        .iter_mut()
        .find(|f| f.name.ends_with("offset"))
        .unwrap();
    let IrParam::Slice { ptr, .. } = &mut offset.params[0] else {
        panic!()
    };
    let data = *ptr;
    *ptr = ValueId(offset.value_types.len() as u32);
    offset.value_types.push(IrType::Ptr);
    let body = offset
        .blocks
        .iter_mut()
        .find(|b| b.insts.iter().any(|i| matches!(i, Inst::Store { .. })))
        .unwrap();
    body.insts.insert(
        0,
        Inst::Load {
            dst: data,
            addr: *ptr,
            offset: 0,
            width: MemWidth::I64,
        },
    );
    word_ir::verify_module(&module).unwrap();
    for func in &module.functions {
        assert!(
            word_ir::simd::schedules(func)
                .iter()
                .any(|s| matches!(s, Some(Schedule::Update(_)))),
            "{}",
            word_ir::format_module(&module)
        );
    }
    run_native(
        &module,
        r#"
#include <stdint.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#pragma clang fp contract(off)
int64_t update(double*,int64_t,double*,int64_t,double,int64_t);
int64_t offset(void*,int64_t,double*,int64_t,double,int64_t,int64_t);
int main(void){
    for(int n=-1;n<=39;n++){
        double a[128],e[128];
        for(int d=-9;d<=10;d++){
            for(int start=0;start<4;start++){
                for(int i=0;i<128;i++)a[i]=e[i]=i/7.0-1;
                for(int i=start;i<n;i++)e[9+d+i]+=1.1*e[9+i];
                if(update(a+9,n,a+9+d,n,1.1,start)!=(n>start?n:start))return 1;
                if(memcmp(a,e,sizeof a))return 2;
            }
        }
        for(int i=0;i<128;i++)a[i]=e[i]=i/7.0-1;
        for(int i=0;i<n;i++)e[i]-=e[2*n+i]/1.1;
        double *p=a;
        if(offset(&p,3*n,a,n,1.1,2,n)!=(n>0?n:0))return 3;
        if(memcmp(a,e,sizeof a))return 4;
    }
    double x[10]={-0x8p-1074,1,2,3,4,5,6,7,8,9}, y[9]={0}, *p=x;
    memcpy(y,&p,sizeof p);
    if(offset(y,9,y,9,1,0,9)!=9)return 5;
    for(int i=1;i<9;i++)if(y[i]!=-x[i+1])return 6;
    size_t page=getpagesize();
    char *mem=mmap(0,2*page,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANON,-1,0);
    if(mem==MAP_FAILED || mprotect(mem+page,page,PROT_NONE))return 7;
    double *end=(double*)(mem+page);
    for(int n=0;n<=17;n++){
        if(update(end-n,n,end-n,n,1.1,0)!=n)return 8;
    }
    return munmap(mem,2*page);
}
"#,
    );
}
