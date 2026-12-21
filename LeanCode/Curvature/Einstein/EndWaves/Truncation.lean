import Curvature.Einstein.EndWaves.Truncation.Jets
import Curvature.Einstein.EndWaves.Constraints
import Curvature.Harmonic.Exterior.Data

/-!
# Uniformly truncating the harmonic data

Step 1 of `st:fe001-1:waves`. Extend both cutoff products across the
inner collar, with the negative sign on the second form. Keep the
metric deviation in the weighted space until after applying the
derivative estimate for the cutoff.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.EndWaves

open Weighted (MemSobolev exterior vol weight)
open Weighted.TensorChange (Comparable)
open Extension.Ball.Density (D₁)
open ConstraintFields (Field Patch)

/-- The annulus in the original spatial variables. -/
def annulus (r R : ℝ) : Set SpatialVector := {x | r < ‖x‖ ∧ ‖x‖ < R}

theorem annulus_open (r R : ℝ) : IsOpen (annulus r R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

structure Truncated (s : ℝ) (p : ℕ) (g l : Field) (h k : ℝ → Field) : Prop where
  large : 1 < s
  bounds : ∀ x ∈ exterior s, Comparable (g x) 4⁻¹ 4
  patch : ∀ R, s+3+20 < R → Patch univ (h R) (k R)
  range : ∀ R, s+3+20 < R → ∀ x, Comparable (h R x) 4⁻¹ 4
  agree : ∀ R, s+3+20 < R → EqOn (h R) g (annulus (s+3) R) ∧
    EqOn (k R) (-l) (annulus (s+3) R)
  flat : ∀ R, s+3+20 < R → ∀ x : SpatialVector, 2*R ≤ ‖x‖ → h R x = 1 ∧ k R x = 0
  gradient : Controlled s p (fun R => D₁ (h R))
  second : Controlled s p k

namespace Truncation

variable {s R : ℝ} {g l : Field}

def first (s : ℝ) (g : Field) (R : ℝ) : Field := 1 + truncate s (g-1) R

theorem first_eq (s : ℝ) (g : Field) (R : ℝ) (x : SpatialVector) :
    first s g R x = cutoff s R x • g x + (1 - cutoff s R x) • (1 : Mat 3) := by
  rw [first,Pi.add_apply,Pi.one_apply,truncate,Pi.sub_apply,Pi.one_apply,
    smul_sub,sub_smul,one_smul]
  abel

theorem gradient (s : ℝ) (g : Field) (R : ℝ) :
    D₁ (first s g R) = D₁ (truncate s (g-1) R) := by
  rw [← Harmonic.Finish.D₁_sub_one (first s g R),first,add_sub_cancel_left]

private theorem two_bounds {A : Mat 3} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : A.PosDef) (hb : Comparable A 4⁻¹ 4) :
    (t • A + (1-t) • (1 : Mat 3)).PosDef ∧
      Comparable (t • A + (1-t) • (1 : Mat 3)) 4⁻¹ 4 := by
  have ht' := sub_nonneg.mpr ht.2
  constructor
  · rcases ht.1.eq_or_lt with h|h
    · rw [← h,zero_smul,sub_zero,one_smul,zero_add]
      exact PosDef.one
    exact (hp.smul h).add_posSemidef (PosSemidef.one.smul ht')
  · intro v
    rw [add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,← Symmetric.inner_eq_dot v v,
      real_inner_self_eq_norm_sq]
    obtain ⟨hl,hu⟩ := hb v
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hl ht.1,
      mul_le_mul_of_nonneg_left hu ht.1,mul_nonneg ht' (sq_nonneg ‖v‖)]

variable (hs : 1 < s) (hR : s+3+20 < R)
include hs hR

theorem patched (h : Patch (exterior s) g l)
    (hb : ∀ x ∈ exterior s, Comparable (g x) 4⁻¹ 4) :
    Patch univ (first s g R) (truncate s l R) ∧
      ∀ x, Comparable (first s g R x) 4⁻¹ 4 := by
  have hsub := Weighted.exterior_anti (show s ≤ s+1 by linarith)
  have hg : ContDiff ℝ ∞ (first s g R) :=
    contDiff_const.add (smooth hs hR ((h.smooth_metric.mono hsub).sub contDiffOn_const))
  have hl := smooth hs hR (h.smooth_second.mono hsub)
  have H (x : SpatialVector) :
      (first s g R x).PosDef ∧ Comparable (first s g R x) 4⁻¹ 4 ∧
        (truncate s l R x).IsSymm := by
    by_cases hx : x ∈ exterior s
    · rw [first_eq]
      have he := two_bounds (cutoff_range hs hR x) (h.positive x hx) (hb x hx)
      exact ⟨he.1,he.2,(h.symmetric x hx).smul _⟩
    rw [first,Pi.add_apply,Pi.one_apply,truncate,truncate,
      cutoff_zero hs hR ((le_of_not_gt hx).trans (by linarith)),zero_smul,zero_smul,add_zero]
    refine ⟨PosDef.one,fun v => ?_,Matrix.isSymm_zero⟩
    rw [one_mulVec,← Symmetric.inner_eq_dot v v,real_inner_self_eq_norm_sq]
    constructor <;> linarith [sq_nonneg ‖v‖]
  exact ⟨⟨isOpen_univ,RicciCoordinates.coord_regular hg.contDiffOn,
    RicciCoordinates.coord_regular hl.contDiffOn,fun x _ => (H x).1,fun x _ => (H x).2.2⟩,
    fun x => (H x).2.1⟩

theorem agreement (g l : Field) :
    EqOn (first s g R) g (annulus (s+3) R) ∧
      EqOn (truncate s l R) l (annulus (s+3) R) := by
  constructor
  · intro x hx
    rw [first_eq,cutoff_one hs hR hx.1.le hx.2.le,sub_self,zero_smul,one_smul,add_zero]
  · intro x hx
    rw [truncate,cutoff_one hs hR hx.1.le hx.2.le,one_smul]

theorem outside (g l : Field) (x : SpatialVector) (hx : 2*R ≤ ‖x‖) :
    first s g R x = 1 ∧ truncate s l R x = 0 := by
  rw [first_eq,truncate,cutoff_off hs hR hx,zero_smul,zero_smul,sub_zero,one_smul,zero_add]
  exact ⟨rfl,rfl⟩

end Truncation

open Truncation (first truncate)

theorem truncation (D : MaximalData) (haf : D.AsymptoticallyFlat) {m : ℕ}
    (hP : D.P m < ⊤) :
    ∃ (s : ℝ) (c : Harmonic.ExteriorChart D.metric s (25/8)) (h k : ℝ → Field),
      IsCompact c.y.sourceᶜ ∧ Truncated s (m+1) c.G (c.J D.k) h k := by
  obtain ⟨s,c,hs,hc,he,hg,_,H⟩ := D.harmonic_data haf
  have ho := (exterior s).isOpen
  have hp := Constraints.patch D c ho c.target.ge
    (eqOn_refl _ _) (eqOn_refl _ _)
  have he' (x) (hx : x ∈ exterior s) : Comparable (c.G x) 4⁻¹ 4 := by
    intro v
    obtain ⟨hl,hu⟩ := he x hx v
    exact ⟨(mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))⟩
  have hsub := Weighted.exterior_anti (show s ≤ s+1 by linarith)
  have hf : ContDiffOn ℝ ∞ (c.G-1) (exterior (s+1)) :=
    (hp.smooth_metric.mono hsub).sub contDiffOn_const
  have hw : MemLp (fun x => (weight x)⁻¹ • (c.G-1) x) 2 (vol (exterior (s+1))) := by
    refine ⟨(((Weighted.weight_smooth.continuous.inv₀ fun x =>
      (Weighted.weight_pos x).ne').continuousOn).smul hf.continuousOn).aestronglyMeasurable
      (exterior (s+1)).isOpen.measurableSet,?_⟩
    exact ((Weighted.TensorWeights.metric_raw hf).mp (hg.restrict hsub)).1
  obtain ⟨h₁,h₂⟩ := H (s+1) (by linarith) (m+1) (fun _ => by simpa using hP)
  refine ⟨s,c,first s c.G,truncate s (-c.J D.k),hc,hs,he',
    fun _ hr => (Truncation.patched hs hr hp he').1,
    fun _ hr => (Truncation.patched hs hr hp he').2,
    fun _ hr => Truncation.agreement hs hr _ _,fun _ hr => Truncation.outside hs hr _ _,?_,?_⟩
  · simp_rw [Truncation.gradient]
    exact Truncation.controlled_gradient hs hf (by rwa [Harmonic.Finish.D₁_sub_one]) hw
  · exact Truncation.controlled hs (hp.smooth_second.mono hsub)
      (h₂.linear (-ContinuousLinearMap.id ℝ (Mat 3)))

end Curvature.Einstein.EndWaves
