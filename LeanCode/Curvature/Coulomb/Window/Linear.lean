import Curvature.Coulomb.Window.Products

/-!
# Linearity of the weak covariant derivative

Algebra of the classes of `st:coulomb-restart:setting`, for the limits in
`st:coulomb-restart:bochner-lemma` and `st:coulomb-restart:sup-lemma`. Entries and connection
terms are linear in the field, so all statements are read in the charts.
-/

open Filter MeasureTheory Set Module Manifold IsManifold Function
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ, X)

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace X M]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {i : ℕ}
    {g : BilinearField I M} {U U' : Field M V i} {W W' : Field M V (i+1)}

theorem slots_add (χ : OpenPartialHomeomorph M X) (a : Fin 3) (J : Fin i → Fin 3) (y : X) :
    slots g χ (U + U') a J y = slots g χ U a J y + slots g χ U' a J y := by
  simp only [slots,← Finset.sum_add_distrib,← smul_add]
  rfl

theorem slots_smul (c : ℝ) (χ : OpenPartialHomeomorph M X) (a : Fin 3) (J : Fin i → Fin 3)
    (y : X) : slots g χ (c • U) a J y = c • slots g χ U a J y := by
  simp only [slots,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm]
  rfl

theorem slots_sub (χ : OpenPartialHomeomorph M X) (a : Fin 3) (J : Fin i → Fin 3) (y : X) :
    slots g χ (U - U') a J y = slots g χ U a J y - slots g χ U' a J y := by
  simp only [slots,← Finset.sum_sub_distrib,← smul_sub]
  rfl

theorem WeakCov.add (h : WeakCov g U W) (h' : WeakCov g U' W') :
    WeakCov g (U + U') (W + W') := by
  intro χ hχ a J
  refine (HasWeakDeriv.add (h χ hχ a J) (h' χ hχ a J)).congr .rfl (.of_forall fun y => ?_)
  refine (add_add_add_comm _ _ _ _).trans (congrArg (entry χ (W + W') (Fin.cons a J) y + ·) ?_)
  exact (slots_add χ a J y).symm

theorem WeakCov.smul [CompleteSpace V] (h : WeakCov g U W) (c : ℝ) :
    WeakCov g (c • U) (c • W) := by
  intro χ hχ a J
  refine (HasWeakDeriv.smul (h χ hχ a J) c).congr .rfl (.of_forall fun y => ?_)
  refine (smul_add _ _ _).trans (congrArg (entry χ (c • W) (Fin.cons a J) y + ·) ?_)
  exact (slots_smul c χ a J y).symm

theorem WeakCov.sub [CompleteSpace V] (h : WeakCov g U W) (h' : WeakCov g U' W') :
    WeakCov g (U - U') (W - W') := by
  have hs := h.add (h'.smul (-1))
  rwa [show U + (-1:ℝ) • U' = U - U' by rw [neg_one_smul,← sub_eq_add_neg],
    show W + (-1:ℝ) • W' = W - W' by rw [neg_one_smul,← sub_eq_add_neg]] at hs

section Smooth

variable [IsManifold I ∞ M]

theorem Smooth.plus (hU : Smooth U) (hW : Smooth U') : Smooth (U + U') :=
  ⟨fun O hO ho Y hY => (hU.regular O hO ho Y hY).add_section (hW.regular O hO ho Y hY)⟩

/-- The classical covariant derivative of a difference. -/
theorem Smooth.cov_sub (hg : SmoothMetric I g) (hU : Smooth U) (hW : Smooth U') :
    cov hg (U - U') = cov hg U - cov hg U' := by
  funext p
  have hχ : chartAt X p ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas p
  have hp := (chartAt X p).map_source (mem_chart_source X p)
  rw [← (chartAt X p).left_inv (mem_chart_source X p)]
  refine entry_ext hχ hp fun J => ?_
  rw [← Fin.cons_self_tail J]
  have h := (hU.sub hW).entry_cov hg hχ (J 0) (Fin.tail J) hp
  have h₁ := hU.entry_cov hg hχ (J 0) (Fin.tail J) hp
  have h₂ := hW.entry_cov hg hχ (J 0) (Fin.tail J) hp
  have hd {F : Field M V i} (hF : Smooth F) :
      DifferentiableAt ℝ (entry (chartAt X p) F (Fin.tail J)) (chartAt X p p) :=
    ((hF.entries hχ (Fin.tail J)).contDiffAt ((chartAt X p).open_target.mem_nhds hp)
      ).differentiableAt (by simp)
  have hf : fderiv ℝ (entry (chartAt X p) (U - U') (Fin.tail J)) (chartAt X p p) (axis (J 0)) =
      fderiv ℝ (entry (chartAt X p) U (Fin.tail J)) (chartAt X p p) (axis (J 0)) -
        fderiv ℝ (entry (chartAt X p) U' (Fin.tail J)) (chartAt X p p) (axis (J 0)) :=
    DFunLike.congr_fun (fderiv_sub (hd hU) (hd hW)) _
  rw [hf,← h₁,← h₂,slots_sub,add_sub_add_comm] at h
  exact add_right_cancel h

variable {v v' : M → V}

omit [IsManifold I ∞ M] in
/-- The differential of a difference. -/
theorem differential_sub (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hv' : ContMDiff I 𝓘(ℝ, V) ∞ v') :
    differential (v - v') = differential v - differential v' := by
  funext p
  refine MultilinearMap.ext fun w => ?_
  exact DFunLike.congr_fun (mvfderiv_sub (hv.mdifferentiableAt (by simp))
    (hv'.mdifferentiableAt (by simp))) (w 0)

/-- The differential of a smooth function is smooth. -/
theorem smooth_differential (hg : SmoothMetric I g) (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) :
    Smooth (differential v) := by
  rw [← differential_eq hg hv]
  exact (smooth_function.mpr hv).derivative hg

omit [IsManifold I ∞ M] in
theorem Tests.compact_differential [T2Space M] (φ : Tests M V) {x : M}
    (hx : x ∉ tsupport φ.val) : differential φ.val x = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz : mvfderiv I φ.val x = 0 :=
    (he.mfderiv_eq («I» := I) (I' := 𝓘(ℝ, V))).trans (mvfderiv_const («I» := I) (0 : V))
  ext v
  rw [differential_apply,hz]
  rfl

end Smooth

end Curvature.Coulomb
