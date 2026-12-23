import Curvature.Parabolic.Path.Spatial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Functions with jointly continuous spatial derivatives

For `st:a19-massive-shear:differentiation`. The class `Reg U n` of functions with `n` jointly
continuous spatial derivatives is defined by recursion. It is closed under bilinear maps and
substitution, contains the smooth functions on a product and the evaluations of smooth maps into
continuous paths, and is local. All orders together give `Parabolic.SpatialRegular`.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Parabolic (spatialDeriv spatialJet SpatialRegular spatialJet_zero)

variable {E E' F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Sets of times and positions with open slices. -/
def Sliced (U : Set (ℝ × E)) : Prop := ∀ z ∈ U, ∀ᶠ x in 𝓝 z.2, (z.1,x) ∈ U

omit [NormedSpace ℝ E] in
theorem sliced_prod {J : Set ℝ} {O : Set E} (hO : IsOpen O) : Sliced (J ×ˢ O) :=
  fun _ hz => mem_of_superset (hO.mem_nhds hz.2) fun _ hx => ⟨hz.1,hx⟩

/-- Functions with `n` jointly continuous spatial derivatives. -/
def Reg (U : Set (ℝ × E)) : ℕ → ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
    (ℝ × E → F) → Prop
  | 0, _, _, _, f => ContinuousOn f U
  | n+1, _, _, _, f => ContinuousOn f U ∧
      (∀ z ∈ U, DifferentiableAt ℝ (fun x => f (z.1,x)) z.2) ∧ Reg U n (spatialDeriv f)

namespace Reg

variable {U : Set (ℝ × E)} {n : ℕ} {f f' : ℝ × E → F} {g : ℝ × E → G}

theorem cont (h : Reg U n f) : ContinuousOn f U := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem congr (hU : Sliced U) (h : Reg U n f) (he : ∀ z ∈ U, f' z = f z) : Reg U n f' := by
  induction n generalizing F with
  | zero => exact ContinuousOn.congr h he
  | succ n ih =>
    have h₁ (z : ℝ × E) (hz : z ∈ U) : (fun x => f' (z.1,x)) =ᶠ[𝓝 z.2] fun x => f (z.1,x) :=
      (hU z hz).mono fun x hx => he _ hx
    exact ⟨h.1.congr he,fun z hz => (h.2.1 z hz).congr_of_eventuallyEq (h₁ z hz),
      ih h.2.2 fun z hz => (h₁ z hz).fderiv_eq⟩

theorem succ_of (hU : Sliced U) (hc : ContinuousOn f U) {f₁ : ℝ × E → E →L[ℝ] F}
    (hd : ∀ z ∈ U, HasFDerivAt (fun x => f (z.1,x)) (f₁ z) z.2) (h : Reg U n f₁) :
    Reg U (n+1) f :=
  ⟨hc,fun z hz => (hd z hz).differentiableAt,h.congr hU fun z hz => (hd z hz).fderiv⟩

theorem of_succ (h : Reg U (n+1) f) : Reg U n f := by
  induction n generalizing F with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem hasDeriv (h : Reg U (n+1) f) {z : ℝ × E} (hz : z ∈ U) :
    HasFDerivAt (fun x => f (z.1,x)) (spatialDeriv f z) z.2 := (h.2.1 z hz).hasFDerivAt

theorem subset {U' : Set (ℝ × E)} (h : Reg U n f) (hs : U' ⊆ U) : Reg U' n f := by
  induction n generalizing F with
  | zero => exact ContinuousOn.mono h hs
  | succ n ih => exact ⟨h.1.mono hs,fun z hz => h.2.1 z (hs hz),ih h.2.2⟩

theorem const (hU : Sliced U) (c : F) : Reg U n fun _ => c := by
  induction n generalizing F with
  | zero => exact continuousOn_const
  | succ n ih => exact succ_of hU continuousOn_const (fun _ _ => hasFDerivAt_const c _) (ih 0)

theorem post (hU : Sliced U) (L : F →L[ℝ] H) (h : Reg U n f) : Reg U n fun z => L (f z) := by
  induction n generalizing F H with
  | zero => exact L.continuous.comp_continuousOn h
  | succ n ih =>
    exact succ_of hU (L.continuous.comp_continuousOn h.1)
      (fun z hz => L.hasFDerivAt.comp z.2 (h.hasDeriv hz))
      (ih (ContinuousLinearMap.compL ℝ E F H L) h.2.2)

theorem add (hU : Sliced U) (h : Reg U n f) (h' : Reg U n f') : Reg U n fun z => f z + f' z := by
  induction n generalizing F with
  | zero => exact ContinuousOn.add h h'
  | succ n ih =>
    exact succ_of hU (h.1.add h'.1) (fun z hz => (h.hasDeriv hz).add (h'.hasDeriv hz))
      (ih h.2.2 h'.2.2)

theorem sum (hU : Sliced U) {κ : Type*} (s : Finset κ) {f : κ → ℝ × E → F}
    (h : ∀ i ∈ s, Reg U n (f i)) : Reg U n fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hU (0:F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hU
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prodMk (hU : Sliced U) (h : Reg U n f) (h' : Reg U n g) :
    Reg U n fun z => (f z,g z) :=
  ((h.post hU (.inl ℝ F G)).add hU (h'.post hU (.inr ℝ F G))).congr hU fun z _ => by simp

theorem bilinear (hU : Sliced U) (Q : F →L[ℝ] G →L[ℝ] H) (h : Reg U n f) (h' : Reg U n g) :
    Reg U n fun z => Q (f z) (g z) := by
  have hc {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
      [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : F →L[ℝ] G →L[ℝ] H)
      {f : ℝ × E → F} {g : ℝ × E → G} (h : ContinuousOn f U) (h' : ContinuousOn g U) :
      ContinuousOn (fun z => Q (f z) (g z)) U :=
    (Q.continuous.comp_continuousOn h).clm_apply h'
  induction n generalizing F G H with
  | zero => exact hc Q h h'
  | succ n ih =>
    exact succ_of hU (hc Q h.1 h'.1)
      (fun z hz => Q.hasFDerivAt_of_bilinear (h.hasDeriv hz) (h'.hasDeriv hz))
      ((ih (Q.precompR E) h.of_succ h'.2.2).add hU (ih (Q.precompL E) h.2.2 h'.of_succ))

/-- Substitution of a function of time and position for the position. -/
theorem substitute (hU : Sliced U) {U' : Set (ℝ × E')} {φ : ℝ × E → E'} {f : ℝ × E' → F}
    (h : Reg U' n f) (hφ : Reg U n φ) (hm : ∀ z ∈ U, (z.1,φ z) ∈ U') :
    Reg U n fun z => f (z.1,φ z) := by
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E' → F}
      (h : ContinuousOn f U') (hφ : ContinuousOn φ U) : ContinuousOn (fun z => f (z.1,φ z)) U :=
    h.comp (continuous_fst.continuousOn.prodMk hφ) hm
  induction n generalizing F with
  | zero => exact hc h hφ
  | succ n ih =>
    exact succ_of hU (hc h.1 hφ.1)
      (fun z hz => HasFDerivAt.comp (g := fun x => f (z.1,x)) z.2 (h.hasDeriv (hm z hz))
        (hφ.hasDeriv hz))
      ((ih h.2.2 hφ.of_succ).bilinear hU (ContinuousLinearMap.compL ℝ E E' F) hφ.2.2)

/-- Smooth functions on a product, the endpoints in time included. -/
theorem of_smooth {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {O : Set E} (hO : IsOpen O)
    (h : ContDiffOn ℝ ∞ f (J ×ˢ O)) : Reg (J ×ˢ O) n f := by
  induction n generalizing F with
  | zero => exact h.continuousOn
  | succ n ih =>
    refine succ_of (f₁ := fun z => (fderivWithin ℝ f (J ×ˢ O) z).comp (.inr ℝ ℝ E))
      (sliced_prod hO) h.continuousOn (fun z hz => ?_) (ih ?_)
    · have h₁ := ((h.differentiableOn (by simp)) z hz).hasFDerivWithinAt
      have h₂ : MapsTo (fun x => (z.1,x)) O (J ×ˢ O) := fun x hx => ⟨hz.1,hx⟩
      exact (HasFDerivWithinAt.comp (g := f) z.2 h₁
        (hasFDerivAt_prodMk_right z.1 z.2).hasFDerivWithinAt h₂).hasFDerivAt (hO.mem_nhds hz.2)
    · exact (h.fderivWithin (UniqueDiffOn.prod hJ hO.uniqueDiffOn) (by simp)).clm_comp
        contDiffOn_const

/-- The class is local. -/
theorem of_local (h : ∀ z ∈ U, ∃ U' : Set (ℝ × E), z ∈ U' ∧ U' ∈ 𝓝[U] z ∧ Reg U' n f) :
    Reg U n f := by
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} (h : ∀ z ∈ U,
      ∃ U' : Set (ℝ × E), z ∈ U' ∧ U' ∈ 𝓝[U] z ∧ ContinuousOn f U') : ContinuousOn f U :=
    fun z hz => by
      obtain ⟨U',h₁,h₂,h₃⟩ := h z hz
      exact (h₃ z h₁).mono_of_mem_nhdsWithin h₂
  induction n generalizing F with
  | zero => exact hc h
  | succ n ih =>
    refine ⟨hc fun z hz => ?_,fun z hz => ?_,ih fun z hz => ?_⟩
    · obtain ⟨U',h₁,h₂,h₃⟩ := h z hz
      exact ⟨U',h₁,h₂,h₃.1⟩
    · obtain ⟨U',h₁,-,h₃⟩ := h z hz
      exact h₃.2.1 z h₁
    · obtain ⟨U',h₁,h₂,h₃⟩ := h z hz
      exact ⟨U',h₁,h₂,h₃.2.2⟩

/-- All orders give jointly continuous spatial jets. -/
theorem spatialRegular (h : ∀ n, Reg U n f) : SpatialRegular ⊤ U f := by
  have h₁ (j : ℕ) : ContinuousOn (spatialJet j f) U ∧ ∀ z ∈ U,
      DifferentiableAt ℝ (iteratedFDeriv ℝ j fun x => f (z.1,x)) z.2 := by
    induction j generalizing F with
    | zero =>
      refine ⟨((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_continuousOn
        (h 0)).congr fun z _ => spatialJet_zero f z,fun z hz => ?_⟩
      rw [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv
        |>.differentiableAt).comp z.2 ((h 1).2.1 z hz)
    | succ j ih =>
      obtain ⟨h₂,h₃⟩ := ih fun n => (h (n+1)).2.2
      let e := continuousMultilinearCurryRightEquiv' ℝ j E F
      have he (t : ℝ) : iteratedFDeriv ℝ (j+1) (fun x => f (t,x)) =
          e.symm ∘ iteratedFDeriv ℝ j fun x => spatialDeriv f (t,x) :=
        funext fun x => iteratedFDeriv_succ_eq_comp_right
      refine ⟨(e.symm.continuous.comp_continuousOn h₂).congr fun z _ => congrFun (he z.1) z.2,
        fun z hz => ?_⟩
      rw [he]
      exact (e.symm.toContinuousLinearEquiv.differentiableAt).comp z.2 (h₃ z hz)
  exact ⟨(h 0).cont,fun j _ => (h₁ j).1,fun j _ => (h₁ j).2⟩

/-- All orders give smooth slices. -/
theorem slice (hU : Sliced U) (h : ∀ n, Reg U n f) {z : ℝ × E} (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (fun x => f (z.1,x)) z.2 := by
  have h₀ : interior {x | (z.1,x) ∈ U} ∈ 𝓝 z.2 := interior_mem_nhds.mpr (hU z hz)
  suffices h₁ : ∀ n : ℕ, ContDiffOn ℝ n (fun x => f (z.1,x)) (interior {x | (z.1,x) ∈ U}) from
    (contDiffOn_infty.mpr h₁).contDiffAt h₀
  have hi {x : E} (hx : x ∈ interior {x | (z.1,x) ∈ U}) : (z.1,x) ∈ U :=
    interior_subset (s := {x | (z.1,x) ∈ U}) hx
  intro n
  have h₂ := h n
  clear h
  induction n generalizing F with
  | zero =>
    exact contDiffOn_zero.mpr (h₂.cont.comp (by fun_prop) fun x hx => hi hx)
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
    refine ⟨fun x hx => (h₂.2.1 (z.1,x) (hi hx)).differentiableWithinAt,by simp,?_⟩
    exact ih h₂.2.2

section Paths

variable [FiniteDimensional ℝ E] {J : Type} [TopologicalSpace J] [CompactSpace J]

/-- A linear map into paths as a path of linear maps. -/
def pathMap : (E →L[ℝ] C(J,F)) →L[ℝ] C(J,E →L[ℝ] F) :=
  ∑ i, ((ContinuousLinearMap.compLeftContinuous ℝ J (ContinuousLinearMap.smulRightL ℝ E F
    (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)))).comp
      (ContinuousLinearMap.apply ℝ C(J,F) (Module.finBasis ℝ E i)))

theorem pathMap_apply (T : E →L[ℝ] C(J,F)) (t : J) (v : E) : pathMap T t v = T v t := by
  have h₁ : pathMap T t v = ∑ i, (Module.finBasis ℝ E).repr v i • T (Module.finBasis ℝ E i) t := by
    have h₂ : (pathMap T : C(J,E →L[ℝ] F)) = ∑ i, ContinuousLinearMap.compLeftContinuous ℝ J
        (ContinuousLinearMap.smulRightL ℝ E F
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)))
            (T (Module.finBasis ℝ E i)) := by
      rw [pathMap,_root_.sum_apply]
      rfl
    rw [h₂,ContinuousMap.sum_apply,_root_.sum_apply]
    rfl
  rw [h₁]
  conv_rhs => rw [← (Module.finBasis ℝ E).sum_repr v,map_sum,ContinuousMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,ContinuousMap.smul_apply]

theorem pathMap_smooth : ContDiff ℝ ∞ fun T : E →L[ℝ] C(J,F) => pathMap T := by
  have hl : IsLinearMap ℝ fun T : E →L[ℝ] C(J,F) => pathMap T :=
    ⟨fun T T' => ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
      change pathMap (T + T') t v = pathMap T t v + pathMap T' t v
      simp only [pathMap_apply]
      rfl,
    fun c T => ContinuousMap.ext fun t => ContinuousLinearMap.ext fun v => by
      change pathMap (c • T) t v = c • pathMap T t v
      simp only [pathMap_apply]
      rfl⟩
  refine (hl.with_bound 1 fun T => ?_).contDiff
  rw [one_mul,ContinuousMap.norm_le _ (norm_nonneg T)]
  refine fun t => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => ?_
  rw [pathMap_apply]
  exact ((T v).norm_coe_le_norm t).trans (T.le_opNorm v)

/-- Evaluations of a smooth map into paths. -/
theorem of_paths {S : ℝ} (hS : 0 ≤ S) {O : Set E} (hO : IsOpen O) {u : E → C(Icc 0 S,F)}
    (hu : ContDiffOn ℝ ∞ u O) :
    Reg (Icc 0 S ×ˢ O) n fun z => u z.2 (projIcc 0 S hS z.1) := by
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → C(Icc 0 S,F)}
      (hu : ContinuousOn u O) :
      ContinuousOn (fun z : ℝ × E => u z.2 (projIcc 0 S hS z.1)) (Icc 0 S ×ˢ O) :=
    ContinuousEval.continuous_eval.comp_continuousOn
      (f := fun z : ℝ × E => (u z.2,projIcc 0 S hS z.1))
        ((hu.comp continuous_snd.continuousOn fun z hz => hz.2).prodMk
          (continuous_projIcc.comp continuous_fst).continuousOn)
  induction n generalizing F with
  | zero => exact hc hu.continuousOn
  | succ n ih =>
    refine succ_of (f₁ := fun z => pathMap (fderiv ℝ u z.2) (projIcc 0 S hS z.1)) (sliced_prod hO)
      (hc hu.continuousOn) (fun z hz => ?_) (ih (u := fun x => pathMap (fderiv ℝ u x)) ?_)
    · have h₁ := ((hu.contDiffAt (hO.mem_nhds hz.2)).differentiableAt (by simp)).hasFDerivAt
      have h₂ := (ContinuousMap.evalCLM ℝ (projIcc 0 S hS z.1)).hasFDerivAt.comp z.2 h₁
      exact h₂.congr_fderiv (ContinuousLinearMap.ext fun v => (pathMap_apply _ _ v).symm)
    · exact pathMap_smooth.comp_contDiffOn (hu.fderiv_of_isOpen (m := ∞) hO (by simp))

end Paths

end Reg

end Curvature.Optical.MassiveShear.Differentiation
