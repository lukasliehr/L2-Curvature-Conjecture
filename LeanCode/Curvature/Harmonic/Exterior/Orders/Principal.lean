import Curvature.Harmonic.Exterior.Orders.Polynomial

/-!
# Principal terms and covariant remainders

The Ricci base expression represents minus twice the Ricci tensor
in harmonic coordinates. The only term with one factor is obtained
by differentiating the metric entry in the principal term at every
step. The same argument for the second form leaves its top partial.

See `st:a3-harmonic-order:coordinates`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.ExteriorChart.Orders

open Calculus.ProductDerivative (Index Field Word Component Factor Term Expression Data
  HasExpansion coefficient step ordered total)
open RicciCoordinates (Mat part axis grad)

def secondBase : Base := fun i j => (Component.second i j).value

def leading (i j : Index) (I : Word) : Expression :=
  fun G J x => ∑ a, ∑ b, (G x)⁻¹ a b *
    ordered (I ++ [a]) ((Component.metric b i j).value G J) x

def quadratic : Base := fun i j G _ x =>
  RicciCoordinates.Q (G x)⁻¹ (grad G x) i j

def ricciBase : Base := fun i j => leading i j [] -
  (fun G J x => 2 * quadratic i j G J x)

theorem second_expansion (i j : Index) : HasExpansion 1 1 (secondBase i j) :=
  HasExpansion.factor ⟨.second i j,[]⟩

theorem leading_expansion (i j : Index) (I : Word) :
    HasExpansion (I.length+2) 1 (leading i j I) := by
  let U := fun a b => (coefficient (MvPolynomial.X (a,b))) *
    (Factor.mk (.metric b i j) (I++[a])).value
  have H (a b : Index) : HasExpansion (I.length+2) 1 (U a b) := by
    have hh := (HasExpansion.coefficient (MvPolynomial.X (a,b))).mul
      (HasExpansion.factor ⟨.metric b i j,I++[a]⟩)
    simpa [U,Factor.degree,Nat.add_assoc] using hh
  exact (finite_sum fun a => finite_sum (H a)).congr (fun _ _ _ => by
    simp [U,coefficient,leading,Factor.value])

theorem quadratic_expansion (i j : Index) : HasExpansion 2 2 (quadratic i j) :=
  polynomial (RicciCoordinates.Q_degree i j)

theorem ricci_expansion (i j : Index) : HasExpansion 2 1 (ricciBase i j) :=
  sub (leading_expansion i j []) ((scale 2 (quadratic_expansion i j)).mono (by decide : 1 ≤ 2))

theorem leading_derivative (i j k : Index) (I : Word) :
    HasExpansion (I.length+3) 2 (step k (leading i j I) - leading i j (k::I)) := by
  let a := fun p q => coefficient (MvPolynomial.X (p,q))
  let b := fun p q => Factor.mk (.metric q i j) (I++[p])
  have H (p q : Index) :
      HasExpansion (I.length+3) 2 (step k (a p q) * (b p q).value) := by
    have hh := (Calculus.ProductDerivative.step_inverse k p q).mul
      (HasExpansion.factor (b p q))
    rw [show 1 + (b p q).degree = I.length+3 by simp [b,Factor.degree]; omega] at hh
    exact hh
  refine (finite_sum fun p => finite_sum (H p)).congr ?_
  intro O G J h x hx
  have he (p q) : a p q G J = fun y => (G y)⁻¹ p q := by
    funext y
    simp [a,coefficient]
  have hl (I) : leading i j I G J = fun y => ∑ p, ∑ q, (G y)⁻¹ p q *
      ordered (I++[p]) ((Component.metric q i j).value G J) y := rfl
  have h₁ (p q) := ((h.coefficient_smooth (MvPolynomial.X (p,q))).contDiffAt
    (h.openSet.mem_nhds hx)).differentiableAt (by simp)
  have h₂ (p q) := ((h.factor_smooth (b p q)).contDiffAt
    (h.openSet.mem_nhds hx)).differentiableAt (by simp)
  have hp (p q) : DifferentiableAt ℝ (fun y => (G y)⁻¹ p q *
      ordered (I++[p]) ((Component.metric q i j).value G J) y) x := by
    have hd : DifferentiableAt ℝ (a p q G J) x := h₁ p q
    rw [he] at hd
    exact hd.mul (h₂ p q)
  simp only [Pi.sub_apply,step,hl,part]
  rw [fderiv_fun_sum (fun p _ => DifferentiableAt.fun_sum fun q _ => hp p q),sum_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fderiv_fun_sum (fun q _ => hp p q),sum_apply,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hprod := directional_product_extension (h₁ p q) (h₂ p q) (axis k)
  change fderiv ℝ (a p q G J * (b p q).value G J) x (axis k) = _ at hprod
  rw [he] at hprod
  have hval : coefficient (MvPolynomial.X (p,q)) G J x = (G x)⁻¹ p q := congrFun (he p q) x
  rw [hval] at hprod
  exact sub_eq_of_eq_add hprod

variable {u : Base} {d : ℕ}

theorem covariant_sub_step (hu : ∀ i j, HasExpansion d 1 (u i j))
    (I : Word) (k i j : Index) {v v' : Expression}
    (hv : HasExpansion (d+I.length) 1 v)
    (h : HasExpansion (d+I.length) 2 (covariant u I.length (slots i j I) - v))
    (hd : HasExpansion (d+I.length+1) 2 (step k v - v')) :
    HasExpansion (d+(k::I).length) 2 (covariant u (k::I).length (slots i j (k::I)) - v') := by
  have h₁ := correction_expansion (covariant_expansion hu I.length) (slots i j (k::I))
  refine (sub ((h.differentiate k).add hd) h₁).congr ?_
  intro O G J hG x hx
  let w := covariant u I.length (slots i j I)
  have hw := ((covariant_expansion hu I.length (slots i j I)).smooth hG).contDiffAt
    (hG.openSet.mem_nhds hx)
  have hw' := (hv.smooth hG).contDiffAt (hG.openSet.mem_nhds hx)
  change (covariant u (I.length+1) (slots i j (k::I)) - v') G J x = _
  rw [covariant,slots_head,slots_tail]
  simp only [Pi.sub_apply,Pi.add_apply,step,part,fderiv_sub
    (hw.differentiableAt (by simp)) (hw'.differentiableAt (by simp)),sub_apply]
  abel

theorem second_remainder (i j : Index) (I : Word) :
    HasExpansion (I.length+1) 2 (covariant secondBase I.length (slots i j I) -
      (fun G J => ordered I (secondBase i j G J))) := by
  induction I with
  | nil => exact HasExpansion.zero.congr (fun _ _ _ => sub_self _)
  | cons k I ih =>
    rw [Nat.add_comm I.length 1] at ih
    rw [Nat.add_comm (k::I).length 1]
    apply covariant_sub_step second_expansion I k i j
      (v := fun G J => ordered I (secondBase i j G J))
    · exact (second_expansion i j).derivative I
    · exact ih
    · exact HasExpansion.zero.congr (fun _ _ _ => sub_self _)

theorem ricci_remainder (i j : Index) (I : Word) :
    HasExpansion (I.length+2) 2 (covariant ricciBase I.length (slots i j I) - leading i j I) := by
  induction I with
  | nil =>
    exact (scale (-2) (quadratic_expansion i j)).congr (fun _ _ _ => by
      change leading i j [] _ _ _ - 2 * quadratic i j _ _ _ - leading i j [] _ _ _ = _
      ring)
  | cons k I ih =>
    have hv := leading_expansion i j I
    have hd := leading_derivative i j k I
    rw [Nat.add_comm I.length 2] at ih hv
    have h := covariant_sub_step ricci_expansion I k i j hv ih
      (show HasExpansion (2+I.length+1) 2 _ from by rw [Nat.add_comm 2 I.length]; exact hd)
    rwa [Nat.add_comm (k::I).length 2]

end Curvature.Harmonic.ExteriorChart.Orders
