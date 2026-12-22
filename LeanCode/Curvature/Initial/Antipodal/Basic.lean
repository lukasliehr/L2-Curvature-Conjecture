import Curvature.Initial.ScalarPackets
import Curvature.Initial.Differentiate
import Curvature.FIO.Gap

/-!
# Scalar plus-branch estimates on bounded spectral sets

Lemma `st:fd085-1:antipodal`. The two bounds are imposed on the input
classes, so they can be used either on each band or on the whole domain.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace ContDiff
noncomputable section

namespace Curvature.Initial.Antipodal
open Angular (Sphere Space)
open ScalarAssembly
open Bounds (D Bounded)
open Inversion (Seed)
open Optical.NormalData (plus)
open Parabolic.Graph (Field)
open FIO (Scalar)

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (ha : A1 u R₀)

def defect (u : Seed) (j : Fin 3) (z : Space × Sphere) : ℂ := Bounds.r u plus z j

include a ha in
theorem defect_bounded (j : Fin 3) : Bounded (defect u j) := by
  let d := a.prepared (ε := 1) ⟨one_pos,le_rfl⟩ ha
  have hc : Continuous (defect u j) := by
    have hr : Continuous (Bounds.r u plus) :=
      (Inversion.q_smooth d.data plus).continuous.sub continuous_snd.subtype_val
    exact Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ j).comp hr)
  have hk : IsCompact (closedBall (0:Space) R₀ ×ˢ (univ : Set Sphere)) :=
    (isCompact_closedBall _ _).prod isCompact_univ
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable,max 0 B,le_max_left _ _,?_⟩
  rintro ⟨x,w⟩
  by_cases hx : ‖x‖ ≤ R₀
  · exact (hB (x,w) ⟨mem_closedBall_zero_iff.mpr hx,trivial⟩).trans (le_max_right _ _)
  simp only [defect,Bounds.r,d.q_exterior plus w (lt_of_not_ge hx).le,sub_self,
    PiLp.zero_apply,Complex.ofReal_zero,norm_zero]
  exact le_max_left _ _

structure Control (U H ε : ℝ) (f : D) : Prop where
  main : extended (a.M plus f) ≤ ENNReal.ofReal U * ‖f.val‖ₑ
  error : ∀ j, extended (a.T plus (defect_bounded a ha j) f) ≤
    ENNReal.ofReal (H * ε) * ‖f.val‖ₑ

variable {a ha} {U H ε : ℝ} {f : D}

theorem Control.mem (h : Control a ha U H ε f) : MemLp (a.M plus f) 2 volume :=
  mem_of_extended ENNReal.ofReal_lt_top h.main

theorem Control.error_mem (h : Control a ha U H ε f) (j : Fin 3) :
    MemLp (a.T plus (defect_bounded a ha j) f) 2 volume :=
  mem_of_extended ENNReal.ofReal_lt_top (h.error j)

theorem norm_le {F : Space → ℂ} (hF : MemLp F 2 volume) {C : ℝ} (hc : 0 ≤ C)
    (h : extended F ≤ ENNReal.ofReal C * ‖f.val‖ₑ) :
    ‖hF.toLp F‖ ≤ C * ‖f.val‖ := by
  rw [extended_eq hF,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul hc] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

structure Window where
  E : Set Space
  measurable : MeasurableSet E
  R : ℝ
  positive : 0 < R
  bound : ∀ ξ ∈ E, ‖ξ‖ ≤ R

namespace Window
variable (W : Window)

abbrev X := FIO.Gap.supported volume W.E

def input : W.X →ₗ[ℂ] D := Submodule.inclusion (by
  intro v hv
  refine ⟨W.R,W.positive,?_⟩
  filter_upwards [hv] with ξ he hx
  exact he fun h => hx.not_ge (W.bound ξ h))

theorem input_mem (v : W.X) : (W.input v).val ∈ W.X := v.property

theorem support (v : W.X) : BallSupport (W.input v) W.R := by
  filter_upwards [W.input_mem v] with ξ he hx
  exact he fun h => hx.not_ge (W.bound ξ h)

theorem radial_mem (v : W.X) : MemLp (Differentiate.radial (W.input v).val) 2 volume :=
  Differentiate.radial_mem (Lp.memLp _) (W.support v)

def radial (v : W.X) : W.X :=
  ⟨(W.radial_mem v).toLp _,by
    change ∀ᵐ ξ ∂volume, ξ ∉ W.E → (W.radial_mem v).toLp (Differentiate.radial (W.input v).val) ξ = 0
    filter_upwards [(W.radial_mem v).coeFn_toLp,W.input_mem v] with ξ he hs hx
    rw [he,Differentiate.radial,hs hx,mul_zero]⟩

theorem radial_ae (v : W.X) :
    ⇑(W.input (W.radial v)).val =ᵐ[volume] Differentiate.radial (W.input v).val :=
  (W.radial_mem v).coeFn_toLp

theorem radial_norm (v : W.X) : ‖(W.input (W.radial v)).val‖ ≤ W.R * ‖v‖ := by
  change _ ≤ W.R * ‖(W.input v).val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [W.radial_ae v,W.support v] with ξ he hs
  rw [he,Differentiate.radial,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rcases le_or_gt ‖ξ‖ W.R with h|h
  · exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  rw [hs h,norm_zero,mul_zero,mul_zero]

end Window
end Curvature.Initial.Antipodal
