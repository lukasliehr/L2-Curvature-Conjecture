import Curvature.Wave.ReductionCoefficients.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Pointwise spacelikeness gives no uniform lower bound

The last assertion of Lemma 18.11(5) (`st:wave:coefficients`).
On the whole two-dimensional spacetime use the smooth diagonal metric
with time coefficient −exp(2x). Both infima vanish, at opposite ends.
-/

open Matrix Set
open scoped Matrix.Norms.L2Operator RealInnerProductSpace ContDiff Real
noncomputable section

namespace Curvature.Wave.CoordinateMetric.Example

def scale (p : Point 1) := Real.exp (p.2 0)

def metric (p : Point 1) : Mat 2 :=
  (-(scale p ^ 2)) • Matrix.single 0 0 1 + Matrix.single 1 1 1

theorem positive (p : Point 1) : 0 < scale p := Real.exp_pos _

theorem smooth : ContDiff ℝ ∞ metric := by
  have hc : ContDiff ℝ ∞ scale :=
    ((EuclideanSpace.proj 0 : Eucl 1 →L[ℝ] ℝ).contDiff.comp contDiff_snd).exp
  exact ((hc.pow 2).neg.smul contDiff_const).add contDiff_const

theorem entries (p : Point 1) :
    metric p 0 0 = -(scale p ^ 2) ∧ metric p 0 1 = 0 ∧
    metric p 1 0 = 0 ∧ metric p 1 1 = 1 := by
  simp [metric]

theorem lorentz (p : Point 1) : Lorentz (metric p) := by
  have hp := sq_pos_of_pos (positive p)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := entries p
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h₁,h₂]
  · rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_two,h₀,h₁,h₂,h₃]
    simpa using hp.ne'
  · let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let l : Fin 2 → ℝ := ![-(scale p ^ 2), 1]
    have he (i) : metric p *ᵥ (e i).ofLp = l i • (e i).ofLp := by
      funext j
      fin_cases i <;> fin_cases j <;>
        simp [e,l,Matrix.mulVec,dotProduct,h₀,h₁,h₂,h₃]
    have hh : {i | l i < 0} = {0} := by
      ext i
      fin_cases i <;> simp [l,hp]
    rw [(Symmetric.eigenbasis_indices e l he).2,hh,ncard_singleton]

def model : CoordinateMetric 1 where
  domain := ⟨by decide,univ,none,isOpen_univ⟩
  g := metric
  smooth := fun k => smooth.contDiffOn.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  lorentz p _ := lorentz p

theorem spatial_eq (p : Point 1) : spatial (metric p) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  exact (entries p).2.2.2

theorem signs (p : Point 1) : Spacelike (metric p) ∧ Timelike (metric p) := by
  rw [Spacelike,spatial_eq,Timelike,(entries p).1]
  exact ⟨Matrix.PosDef.one,neg_lt_zero.mpr (sq_pos_of_pos (positive p))⟩

theorem coefficients (p : Point 1) :
    n (metric p) = scale p ∧ ρ (metric p) = scale p ∧
    a (metric p) = (scale p)⁻¹ ∧ c (metric p) = scale p • (1 : Mat 1) := by
  have hs := (signs p).1
  have hg := lorentz p
  have hr : row (metric p) = 0 := by
    funext j
    fin_cases j
    exact (entries p).2.1
  have hb : β (metric p) = 0 := by rw [β,hr,mulVec_zero]
  have hn : n (metric p) = scale p := by
    rw [n,shiftSq,hb,zero_dotProduct,(entries p).1,zero_sub,neg_neg,Real.sqrt_sq (positive p).le]
  have hd : ρ (metric p) = scale p := by
    rw [density hg hs,hn,spatial_eq,Matrix.det_one,Real.sqrt_one,mul_one]
  refine ⟨hn,hd,?_,?_⟩
  · rw [a_eq hg hs,hn,hd]
    have h := (positive p).ne'
    field_simp
  · rw [c,hd,inverse_spatial hg hs,hb,spatial_eq]
    simp

theorem least_eq_scale (p : Point 1) : least (c (metric p)) = scale p := by
  obtain ⟨v,hv,he⟩ := (least_attained (c_symm (lorentz p))).1
  change ‖v‖ = 1 at hv
  change v.ofLp ⬝ᵥ c (metric p) *ᵥ v.ofLp = _ at he
  rw [← he,(coefficients p).2.2.2,smul_mulVec,one_mulVec,dotProduct_smul,
    ← Symmetric.inner_eq_dot,real_inner_self_eq_norm_sq,hv,one_pow,smul_eq_mul,mul_one]

theorem small_a {r : ℝ} (hr : 0 < r) : ∃ p, a (metric p) < r := by
  refine ⟨(0,EuclideanSpace.single 0 (-Real.log (r/2))),?_⟩
  rw [(coefficients _).2.2.1]
  simp only [scale,PiLp.single_apply,if_true,Real.exp_neg,
    Real.exp_log (by positivity : 0 < r / 2),inv_inv]
  linarith

theorem infima :
    sInf (range (fun p => a (metric p))) = 0 ∧
    sInf (range (fun p => least (c (metric p)))) = 0 := by
  constructor
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (range_nonempty _) ?_ ?_
    · rintro _ ⟨p,rfl⟩
      exact (a_pos (lorentz p) (signs p).1).le
    · intro r hr
      obtain ⟨p,hp⟩ := small_a hr
      exact ⟨_,mem_range_self p,hp⟩
  · refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (range_nonempty _) ?_ ?_
    · rintro _ ⟨p,rfl⟩
      exact (positive p).le.trans_eq (least_eq_scale p).symm
    · intro r hr
      refine ⟨_,mem_range_self (0,EuclideanSpace.single 0 (Real.log (r/2))),?_⟩
      rw [least_eq_scale]
      simp only [scale,PiLp.single_apply,if_true,Real.exp_log (by positivity : 0 < r / 2)]
      linarith

/-- The example is a single coordinate metric on the whole open space.
Already one output component precludes any positive uniform bound. -/
theorem not_uniform :
    model.domain.carrier = univ ∧
    (∀ p, Spacelike (model.g p) ∧ Timelike (model.g p)) ∧
    ¬∃ l : ℝ, 0 < l ∧ ∀ p ∈ model.domain.carrier, ∀ x : State 1 1,
      l * ‖x‖ ^ 2 ≤ ⟪x,block (model.g p) 1 x⟫ := by
  refine ⟨rfl,signs,?_⟩
  rintro ⟨l,hl,h⟩
  obtain ⟨p,hp⟩ := small_a hl
  have he := h p (mem_univ _) (state 0 (EuclideanSpace.single 0 1) 0)
  rw [state_norm_sq,block_quadratic] at he
  exact hp.not_ge (by simpa [model] using he)

end Curvature.Wave.CoordinateMetric.Example
