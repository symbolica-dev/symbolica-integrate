//! Regression cases from RuleBasedIntegration/Rubi#66 and PRs #67 and #68.
use super::*;
use std::collections::HashMap;

// Exercise even rules that are normally shadowed. Capture recursive integrals
// before dispatch so that a later rule cannot mask an incorrect transformation.
fn apply(order: u16, f: &Atom) -> Option<Atom> {
    let rule = rubi_rules()
        .iter()
        .find(|r| r.downvalue_order == Some(order))
        .unwrap();
    let _capture = RubiRhsCapture::push();
    let input = if (3042..4947).contains(&order) {
        rubi_inertize_builtin_trig_heads(f)
    } else {
        f.clone()
    };
    matcher_rule(&input, symbol!("x"), rule)
}

#[track_caller]
fn check_residual(residual: Atom, context: impl std::fmt::Display) {
    let x = symbol!("x");
    for point in [0.23, 0.37] {
        let values = HashMap::from([(Atom::var(x), Complex::new(point, 0.03))]);
        let error = residual
            .evaluate(&values)
            .unwrap_or_else(|e| panic!("{context}: {e:?}"));
        assert!(
            error.re.abs() < 1e-7 && error.im.abs() < 1e-7,
            "{context}: {error:?}"
        );
    }
}

#[test]
fn completed_primitives() {
    let x = symbol!("x");
    for input in [
        "1/((1+x)*(8-72*x^2)^(1/3))",
        "x/(1-2/3*x^5)",
        "x/(1+2/3*x^5)",
        "x*(1/2+3*x-2*x^2-2*x^3)/(x/2+3/2*x^2)^(3/2)",
        "log(x+(x^2)^(1/2))",
        "log(x+(x^2)^(1/2))/x^(1/2)",
        "sin(log(x))/x",
        "(2+sin(log(x)))/x",
        "erf(log(x))/x",
        "(3+6*x)^(1/2)*erf(2*log(1+2*x))",
        "exp(1i*x)*csc(x)^3",
        "sin(x)^3*(1+2*sec(x)^2+3*sec(x)^4)^2",
        "tan(x)^3*(1+2*sec(x)^2+3*sec(x)^4)^2",
        "1/((1-4*x^2)^(1/2)*acos(2*x))",
        "1/((1+x^2)^(1/2)*acoth(x/(1+x^2)^(1/2)))",
        "acoth(x/(1+x^2)^(1/2))^2/(1+x^2)^(1/2)",
    ] {
        let f = parse!(input);
        let primitive = f.integrate(x).unwrap_or_else(|e| panic!("{input}: {e}"));
        check_residual(primitive.derivative(x) - &f, &f);
    }
    let w = Atom::var(x).product_log();
    let f = &w / (Atom::num(2) + Atom::num(2) * &w);
    assert!(
        (f.integrate(x).unwrap().derivative(x) - f)
            .together()
            .is_zero()
    );
}

#[test]
fn rejects_invalid_bindings() {
    for (order, input) in [
        (472, "(1+x)^(1/3)*(1-x^2)^x"),
        (473, "(1+x)^(1/3)*(x^2-1)^x"),
        (1137, "x^(1/3)*(x+x^2)^x"),
        (1138, "(7+x)^(1/3)*(-56-x+x^2)^x"),
        (1139, "(-7+x)^(1/3)*(-56+x+x^2)^x"),
        (1638, "x^2*(x^2+x^4)^(-3/2)/(1+x^2)"),
        (1642, "x^(-2)*(x^2+x^4)^(-3/2)/(1+x^2)"),
        (1890, "(2+2*x)*(1+(1+x)^2)^x*(1+(1+x)^4)"),
        (1964, "x^2/(x+x^3+2*x^5)^(1/2)"),
        (2165, "x*(1/2+3*x-2*x^2-2*x^3)/(x/2+3/2*x^2)^(3/2)"),
        (2600, "(1+x)^x*(2+x)^2"),
        (2601, "(1+x)^(1/2)*(2+x)^(x+1)"),
        (2602, "(1+x)^(-2)*(2+x)^x"),
        (2603, "(1+x)^(x-1)*(2+x)^(1/2)"),
        (2604, "(1+x)^x*(2+x)^(1/2)"),
        (2877, "log((2+3*x)^m)*log(1+2*x)"),
        (2917, "x^(1/2)*(1+x)*(1+log(2+x))^x"),
        (2928, "x^(3/2)*(1+x^2)*log(1+x)^(1/x)"),
        (3014, "log(x+(x^2)^(1/2))"),
        (3016, "log(x+(x^2)^(1/2))/x^(1/2)"),
        (3690, "1/(a+b*sin(x)^(-4))"),
        (3749, "tan(x)^3*(1+sin(x)^2+sin(x)^3)^(1/2)"),
        (3750, "cot(x)^3*(2+cos(x)+3*cos(x)^3)^(1/2)"),
        (3759, "cot(x)^3*(1+sin(x)^2+sin(x)^3)^(1/2)"),
        (3760, "tan(x)^3*(1+cos(x)^2+cos(x)^3)^(1/2)"),
        (4174, "cos(x)^3*(-1+cot(x)^2+tan(x)^4)"),
        (4657, "cot(x)^3*(a+b*csc(x)^2+c*sec(x)^4)^2"),
        (4659, "cot(x)^2*(a+b*csc(x)^2+c*sec(x)^4)^(1/2)"),
        (4801, "sin(x)/(cos(x)^(1/2)*sin(2*x)^(1/2))"),
        (4802, "cos(x)^2/(sin(x)^(1/2)*sin(2*x)^(1/2))"),
        (4801, "cos(x)^(1/2)*sin(x)^(-3/2)*sin(2*x)^(1/2)"),
        (4802, "sin(x)^(1/2)*cos(x)^(-3/2)*sin(2*x)^(1/2)"),
        (5457, "x*atan(x)^x/(1+x^2)"),
        (5458, "x*acot(x)^x/(1+x^2)"),
        (5589, "(1+1i/x)^(1/3)*exp(2i*atanh(x))"),
        (5653, "exp(1i/2*acoth(1+2*x))/x^2"),
        (5654, "(3+x)^(1/3)*exp(acoth(1+2*x))"),
        (6548, "x*atanh(x)^x/(1-x^2)"),
        (6549, "x*acoth(x)^x/(1-x^2)"),
        (6971, "(2+3*x)^2*erf(2*log(1+2*x))"),
    ] {
        assert!(
            apply(order, &parse!(input)).is_none(),
            "rule {order} accepted {input}"
        );
    }
}

#[test]
fn transformations_preserve_the_integrand() {
    let x = symbol!("x");
    let x0 = symbol!("x0");
    for (order, input) in [
        (387, "x*(2+3*x^2)^(-5/2)/(1+x^2)"),
        (985, "x/((3+2*x^4)^(5/2)*(1+x^4))"),
        (447, "(3*x)^(1/3)*(1+x^2)^(1/3)*(2+x^2)^(1/4)*(4+x^2)"),
        (448, "(3*x)^(1/3)*(1+x^2)^(1/3)*(2+x^2)^(1/4)*(4+x^2)^2"),
        (1055, "(3*x)^(1/3)*(1+x^3)^(1/3)*(2+x^3)^(1/4)*(4+x^3)"),
        (1056, "(3*x)^(1/3)*(1+x^3)^(1/3)*(2+x^3)^(1/4)*(4+x^3)^2"),
        (855, "x/((-3/4+x^(5/2))^(2/5)*(1/2+2/3*x^(5/2))^(2/5))"),
        (857, "x^2*(1/2+2/3*x^2)^(-1/4)*(-3/4+x^2)^(-1/4)"),
        (1138, "(7+x)^(1/3)/(-56-x+x^2)^(5/4)"),
        (1592, "(3*x)^(1/3)*(2+x^2)^(1/2)/(1+x^2+x^4)"),
        (1593, "(3*x)^(1/3)*(2+x^2)^(1/2)/(1+x^4)"),
        (1817, "(3*x)^(1/2)*(2+x^3)^(1/3)/(1+x^6)"),
        (2054, "(-x)^(1/2)*((1-x^(3/2))/(2+x^(3/2)))^(1/3)"),
        (2130, "(3+x^2)*(1-4*x+4*x^2)^(1/3)*(2+x+x^2)^(1/2)"),
        (2131, "(3+x^2)*(1-4*x+4*x^2)^(1/3)*(2+x^2)^(1/2)"),
        (2445, "x^2*(1+x^6)*(x^2+2*x^4)^(1/2)"),
        (2927, "x*(1+x^2)^(1/2)*log(1+x^(1/2))"),
        (3678, "(3*cos(x))^(1/2)*sin(x)^3*(1+2*sin(x)^2)"),
        (3721, "(2+cos(x)^2+3*sin(x)^6)^2/sin(x)^4"),
        (3722, "(2+sin(x)^2+3*cos(x)^4)^2/cos(x)^2"),
        (3749, "tan(x)^3*(1+sin(x)^2+sin(x)^4)^(1/2)"),
        (3750, "cot(x)^3*(1+cos(x)^2+cos(x)^4)^(1/2)"),
        (3759, "cot(x)^3*(1+sin(x)^2+sin(x)^4)^(1/2)"),
        (3760, "tan(x)^3*(1+cos(x)^2+cos(x)^4)^(1/2)"),
        (4174, "cos(x)^3*(-1+cot(x)^2+cot(x)^4)"),
        (4189, "cot(x)^(1/3)*(1+tan(x)^2+3*tan(x)^4)^(1/2)"),
        (4190, "tan(x)^(1/3)*(1+cot(x)^2+3*cot(x)^4)^(1/2)"),
        // Here pulling a fourth power out of the square root changes its branch.
        (4189, "cot(x+1i)^(1/3)*(1+tan(x+1i)^2+3*tan(x+1i)^4)^(1/2)"),
        (4190, "tan(x+1i)^(1/3)*(1+cot(x+1i)^2+3*cot(x+1i)^4)^(1/2)"),
        (4437, "(1+2*csc(x))^2*(3*(2*csc(x))^(3/2))^(1/3)"),
        (4647, "cos(x)^3*(1+2*csc(x)^2+3*csc(x)^4)^2"),
        (4657, "cot(x)^3*(1+2*csc(x)^2+3*csc(x)^4)^2"),
        (4801, "cos(x)^(1/2)*sin(x)^2*sin(2*x)^(1/2)"),
        (4802, "sin(x)^(1/2)*cos(x)^2*sin(2*x)^(1/2)"),
        (5526, "acot(x)*log(1+1i*x)/(1+x^2)"),
        (5589, "(1+1i/x)^(1/3)*exp(2i*atan(x))"),
        (5620, "(-2-2*x-x^2)^(1/2)*exp(atan(1+x))"),
        (5626, "x^2*exp(acot(2*x))"),
        (5628, "x^(1/2)*exp(acot(x))"),
        (5653, "exp(1i/2*acot(1+2*x))/x^2"),
        (5654, "(3+x)^(1/3)*exp(acot(1+2*x))"),
        (5656, "(-2-2*x-x^2)^(1/2)*exp(acot(1+x))"),
        (6549, "x/((1-x^2)*acoth(x)^2)"),
        (6670, "(3+4*x+x^2)^(1/2)*acoth(2+x)"),
        (6715, "(-3/4+x+x^2)^(1/2)*exp(atanh(1/2+x))"),
        (6757, "(-3/4+x+x^2)^(1/2)*exp(acoth(1/2+x))"),
    ] {
        let f = parse!(input);
        let rhs = apply(order, &f).unwrap_or_else(|| panic!("rule {order} rejected {f}"));
        // For a held integral of h with respect to g, only its value and
        // derivative at x0 matter. Use an arbitrary value and slope h*g'.
        let local = rhs.replace_map(|part, _, out| {
            if let AtomView::Fun(fun) = part
                && fun.get_symbol() == rubi_symbols().rubi_int
            {
                **out = Atom::num(1)
                    + (Atom::var(x) - Atom::var(x0)) * fun.get(0) * fun.get(1).derivative(x);
            }
        });
        let derivative = substitute_symbol(&local.derivative(x), x0, Atom::var(x));
        check_residual(derivative - &f, format_args!("rule {order} on {f}"));
    }
}

#[test]
fn logarithmic_substitutions_integrate_the_special_function() {
    let t = parse!("log(c*x^2)");
    let z = parse!("d*(a+b*log(c*x^2))");
    for (order, function) in [
        (6954, z.erf()),
        (7024, z.fresnel_s()),
        (7047, z.exp_integral_ei()),
        (7079, z.sin_integral()),
        (7108, z.cosh_integral()),
        (7131, z.rubi_gamma(parse!("p"))),
    ] {
        let input = &function / symbol!("x");
        let expected = rubi_symbols().rubi_int.call((function, &t)) / 2;
        assert_eq!(apply(order, &input), Some(expected), "rule {order}");
    }
}
