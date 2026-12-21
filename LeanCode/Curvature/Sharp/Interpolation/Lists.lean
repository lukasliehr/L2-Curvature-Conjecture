import Curvature.Sharp.Interpolation.Range

/-!
# Quadratic interpolation of finite lists

For `sc:sharp:interpolation` (a), one may also keep the lists
outside the function spaces. The endpoint norms are square sums
and the minima for the individual components are attained
simultaneously. The interpolation identity permits infinite sums
of extended costs, even for a list of length one.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs Complexified embedL2)
open Curvature.Interpolation (Pair inclusion c)

abbrev Array (ι : Type*) (E : Type*) := PiLp 2 (fun _ : ι => E)

variable {𝕜 : Type*} [RCLike 𝕜] {Z E F : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {ι : Type*} [Fintype ι] {r s : ℝ}

section Product
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

def rows (ι : Type*) [Fintype ι] (A : F →ₗ[𝕜] E) : Array ι F →ₗ[𝕜] Array ι E where
  toFun x := WithLp.toLp 2 fun i => A (x i)
  map_add' x y := PiLp.ext fun i => map_add A (x i) (y i)
  map_smul' t x := PiLp.ext fun i => map_smul A t (x i)

theorem rows_injective {A : F →ₗ[𝕜] E} (hA : Function.Injective A) :
    Function.Injective (rows ι A) := by
  intro u v he
  exact PiLp.ext fun i => hA (congrArg (fun z : Array ι E => z i) he)

def lists (ι : Type*) [Fintype ι] (P : Pair 𝕜 G E F) :
    Pair 𝕜 (Array ι G) (Array ι E) (Array ι F) :=
  ⟨rows ι P.left,rows ι P.right,rows_injective P.left_injective,
    rows_injective P.right_injective⟩

def Attained (P : Pair 𝕜 G E F) :=
  ∀ r : ℝ, 0 < r → ∀ u, ∃ x y, P.left x + P.right y = u ∧
    P.K r u ^ 2 = ‖x‖^2 + r^2 * ‖y‖^2

variable {P : Pair 𝕜 G E F}

theorem Attained.total (h : Attained P) (u) : u ∈ P.total := by
  obtain ⟨x,y,hxy,_⟩ := h _ one_pos u
  exact P.mem_total.mpr ⟨x,y,hxy⟩

theorem Attained.lists_total (h : Attained P) (z : Array ι G) : z ∈ (lists ι P).total := by
  choose x y he _ using fun i => h _ one_pos (z i)
  exact (lists ι P).mem_total.mpr
    ⟨WithLp.toLp 2 x,WithLp.toLp 2 y,PiLp.ext fun i => he i⟩

theorem Attained.K_sq (h : Attained P) (hr : 0 < r) (z : Array ι G) :
    (lists ι P).K r z ^ 2 = ∑ i, P.K r (z i) ^ 2 := by
  choose x y he hv using fun i => h r hr (z i)
  let a := WithLp.toLp 2 x
  let b := WithLp.toLp 2 y
  have hh : ‖a‖^2 + r^2 * ‖b‖^2 = ∑ i, P.K r (z i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hv i).symm
  refine Eq.trans ((lists ι P).K_sq_minimum (h.lists_total z) hr
    (x := a) (y := b) (PiLp.ext fun i => he i) ?_) hh
  intro u v huv
  rw [hh,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Pair.cost_sq]
  exact pow_le_pow_left₀ (P.K_nonneg r (h.total _)) (P.K_le hr
    (congrArg (fun t : Array ι G => t i) huv)) _

theorem Attained.size_sq (h : Attained P) (s : ℝ) (z : Array ι G) :
    (lists ι P).size s z ^ 2 = ∑ i, P.size s (z i) ^ 2 := by
  have hm (i : ι) (_ : i ∈ Finset.univ) : Measurable fun r : ℝ =>
      ENNReal.ofReal r⁻¹ * P.weighted s (z i) r ^ 2 :=
    measurable_id.inv.ennreal_ofReal.mul ((P.measurable_weighted s (h.total _)).pow_const (2:ℕ))
  rw [Pair.size_sq _ _ (h.lists_total z)]
  simp_rw [fun i => P.size_sq s (h.total (z i))]
  rw [← lintegral_finsetSum _ hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [Pair.weighted,mul_pow,← ENNReal.ofReal_pow ((lists ι P).K_nonneg r (h.lists_total z)),
    h.K_sq hr z,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (P.K_nonneg r (h.total _))]

end Product

end Curvature.Sharp.Interpolation
