import Curvature.Graph.WeakCoordinates.Density
import Curvature.Green.Weak.Local
import Curvature.Measure.Mollifier.Product
import Curvature.Sobolev.ComplexTests

/-!
# Weak coordinate jets on open sets of three-space

For `st:fm030-1:weak-coordinates`, keep the actual linear and bilinear
maps. Each ordered component uses the compact real test convention.
The first slot of the Hessian differentiates the second one.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph

open Sobolev
open Green (LocalLp)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}

abbrev src (P : OpenPartialHomeomorph X X) : Opens X := ⟨P.source,P.open_source⟩
abbrev tgt (P : OpenPartialHomeomorph X X) : Opens X := ⟨P.target,P.open_target⟩

structure WeakOne (Ω : Opens X) (p : ℝ≥0∞) (f : X → E) (A : X → X →L[ℝ] E) : Prop where
  value : LocalLp volume Ω p f
  first : ∀ i : Fin 3, LocalLp volume Ω p (fun x => A x (axis i))
  weak : ∀ i : Fin 3, HasWeakDeriv volume Ω [axis i] f (fun x => A x (axis i))

structure WeakTwo (Ω : Opens X) (p : ℝ≥0∞) (f : X → E) (A : X → X →L[ℝ] E)
    (H : X → X →L[ℝ] X →L[ℝ] E) : Prop extends WeakOne Ω p f A where
  second : ∀ i j : Fin 3, LocalLp volume Ω p (fun x => H x (axis i) (axis j))
  hessian : ∀ i j : Fin 3, HasWeakDeriv volume Ω [axis i,axis j] f
    (fun x => H x (axis i) (axis j))

theorem WeakTwo.column (h : WeakTwo Ω p f A H) (j : Fin 3) :
    WeakOne Ω p (fun x => A x (axis j)) (fun x => (H x).flip (axis j)) :=
  ⟨h.first j,fun i => h.second i j,fun i =>
    (h.weak j).of_append ((h.hessian i j).perm (List.Perm.swap _ _ []))⟩

theorem WeakTwo.of_columns (h : WeakOne Ω p f A)
    (h' : ∀ j : Fin 3, WeakOne Ω p (fun x => A x (axis j)) (fun x => (H x).flip (axis j))) :
    WeakTwo Ω p f A H :=
  ⟨h,fun i j => (h' j).first i,fun i j =>
    ((h.weak j).append ((h' j).weak i)).perm (List.Perm.swap _ _ [])⟩

theorem applied_sum (L : X →L[ℝ] E) (v : X) :
    L v = ∑ i : Fin 3, v i • L (axis i) := by
  conv_lhs => rw [← sum_coord_axis v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

theorem axis_ext {L L' : X →L[ℝ] E} (h : ∀ i : Fin 3, L (axis i) = L' (axis i)) : L = L' := by
  ext1 v
  rw [applied_sum L,applied_sum L']
  simp_rw [h]

theorem WeakOne.unique [CompleteSpace E] {G : X → X →L[ℝ] E}
    (h : WeakOne Ω p f A) (h' : WeakOne Ω p f G) :
    A =ᵐ[volume.restrict (Ω : Set X)] G := by
  filter_upwards [ae_all_iff.mpr (fun i => (h.weak i).unique (h'.weak i))] with x hx
  exact axis_ext hx

theorem WeakTwo.unique [CompleteSpace E] {G : X → X →L[ℝ] E}
    {B : X → X →L[ℝ] X →L[ℝ] E} (h : WeakTwo Ω p f A H) (h' : WeakTwo Ω p f G B) :
    H =ᵐ[volume.restrict (Ω : Set X)] B := by
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun j => (h.hessian i j).unique (h'.hessian i j)))] with x hx
  exact axis_ext fun i => axis_ext (hx i)

theorem WeakTwo.symmetric [CompleteSpace E] (h : WeakTwo Ω p f A H) :
    ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ v w, H x v w = H x w v := by
  have he : H =ᵐ[volume.restrict (Ω : Set X)] (fun x => (H x).flip) :=
    h.unique (G := A) ⟨h.toWeakOne,fun i j => h.second j i,fun i j =>
      (h.hessian j i).perm (List.Perm.swap _ _ [])⟩
  filter_upwards [he] with x hx
  exact fun v w => DFunLike.congr_fun (DFunLike.congr_fun hx v) w

omit [NormedSpace ℝ E] in
theorem local_continuous (hf : ContinuousOn f Ω) : LocalLp volume Ω p f := by
  intro K hk hK
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hk)
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (memLp_const (μ := volume.restrict K) C).mono'
    ((hf.mono hk).aestronglyMeasurable hK.measurableSet)
    ((ae_restrict_mem hK.measurableSet).mono fun _ hx => hC _ hx)

theorem WeakOne.classical (hf : ContDiffOn ℝ 1 f Ω) : WeakOne Ω p f (fderiv ℝ f) :=
  ⟨local_continuous hf.continuousOn,fun _ =>
    local_continuous ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      continuousOn_const),fun i => hasWeakDeriv_of_contDiffOn hf (axis i)⟩

theorem WeakTwo.classical (hf : ContDiffOn ℝ 2 f Ω) :
    WeakTwo Ω p f (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f)) := by
  refine of_columns (.classical (hf.of_le (by norm_num))) fun j => ?_
  have hd : ContDiffOn ℝ 1 (fderiv ℝ f) Ω :=
    hf.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hh : WeakOne Ω p (fun x => fderiv ℝ f x (axis j))
      (fderiv ℝ (fun x => fderiv ℝ f x (axis j))) :=
    .classical (hd.clm_apply contDiffOn_const)
  have he (x) (hx : x ∈ Ω) :
      fderiv ℝ (fun x => fderiv ℝ f x (axis j)) x = (fderiv ℝ (fderiv ℝ f) x).flip (axis j) := by
    rw [fderiv_clm_apply ((hd.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)
      (differentiableAt_const (axis j))]
    simp
  refine ⟨hh.value,?_,?_⟩
  · intro i K hk hK
    refine (hh.first i K hk hK).ae_eq ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact DFunLike.congr_fun (he x (hk hx)) _
  · intro i
    refine (hh.weak i).congr EventuallyEq.rfl ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact DFunLike.congr_fun (he x hx) _

end Curvature.Graph
