import Curvature.Geometry.Temporal.Basic

/-!
# Charts whose first coordinate is the original clock

For `st:main:normal-product` the image is the intersection of an open
set in ℝ × X with the allowed real times. At a terminal cap, real
time still increases outwards. Both directions have smooth extensions
in the full ambient model.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

structure ClockChart (I : ModelWithCorners ℝ E H) (J : Time.Domain) (t : M → ℝ) (p : M) where
  e : PartialEquiv M Model
  mem : p ∈ e.source
  open_source : IsOpen e.source
  continuous : ContinuousOn e e.source
  continuous_inv : ContinuousOn e.symm e.target
  W : Set Model
  isOpen : IsOpen W
  target : e.target = W ∩ (J.carrier ×ˢ (univ : Set X))
  time : ∀ q ∈ e.source, (e q).1 = t q
  forward : ∀ q ∈ e.source, ∀ a, q ∈ (extChartAt I a).source →
    ∃ (f : E → Model) (U : Set E), IsOpen U ∧ extChartAt I a q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ e.source ∧
        f (extChartAt I a z) = e z
  inverse : ∀ q ∈ e.source, ∀ a, q ∈ (extChartAt I a).source →
    ∃ (f : Model → E) (U : Set Model), IsOpen U ∧ e q ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      ∀ y ∈ e.target, y ∈ U → e.symm y ∈ (extChartAt I a).source ∧
        f y = extChartAt I a (e.symm y)

namespace ClockChart

variable {I : ModelWithCorners ℝ E H} {J : Time.Domain} {t : M → ℝ} {p q : M}
    {g : BilinearField I M} (c : ClockChart I J t p)

local notation "A" => 𝓘(ℝ,Model)

theorem mem_W (hq : q ∈ c.e.source) : c.e q ∈ c.W := by
  have he := c.e.map_source hq
  rw [c.target] at he
  exact he.1

theorem inverse_time {y : Model} (hy : y ∈ c.e.target) : t (c.e.symm y) = y.1 := by
  rw [← c.time _ (c.e.map_target hy),c.e.right_inv hy]

theorem smooth (hq : q ∈ c.e.source) : ContMDiffAt I A ∞ c.e q := by
  have ha := mem_extChartAt_source (I := I) q
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.forward q hq q ha
  have h := (hf.contDiffAt (ho.mem_nhds hm)).contMDiffAt
  apply (h.comp q contMDiffAt_extChartAt).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds' ha,
    (continuousAt_extChartAt' ha).preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
  exact (he z hz hU).2.symm

theorem inverse_smooth : ContMDiffOn A I ∞ c.e.symm c.e.target := by
  intro y hy
  rw [contMDiffWithinAt_iff_target,contMDiffWithinAt_iff_contDiffWithinAt]
  refine ⟨c.continuous_inv y hy,?_⟩
  let q := c.e.symm y
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.inverse q (c.e.map_target hy) q (mem_extChartAt_source q)
  rw [show c.e q = y from c.e.right_inv hy] at hm
  apply (hf.contDiffAt (ho.mem_nhds hm)).contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hy
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hm)] with z hz hu
  exact (he _ hz hu).2.symm

theorem derivative [IsManifold I 1 M] {a : M} (ha : q ∈ (extChartAt I a).source)
    {f : E → Model} {U : Set E} (ho : IsOpen U) (hm : extChartAt I a q ∈ U)
    (hf : ContDiffOn ℝ ∞ f U)
    (he : ∀ z ∈ (extChartAt I a).source, extChartAt I a z ∈ U → z ∈ c.e.source ∧
      f (extChartAt I a z) = c.e z) :
    mfderiv I A c.e q = (fderiv ℝ f (extChartAt I a q)).comp (chartD I a q) := by
  have hu : c.e =ᶠ[𝓝 q] f ∘ extChartAt I a := by
    filter_upwards [extChartAt_source_mem_nhds' ha,
      (continuousAt_extChartAt' ha).preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
    exact (he z hz hU).2.symm
  have hd := ((hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).mdifferentiableAt
  have hx : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I a) q :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])
  rw [hu.mfderiv_eq, mfderiv_comp _ hd hx, mfderiv_eq_fderiv]
  rfl

theorem injective [IsManifold I 1 M] (hq : q ∈ c.e.source) :
    Function.Injective (mfderiv I A c.e q) := by
  have ha := mem_extChartAt_source (I := I) q
  obtain ⟨f,U,ho,hm,hf,he⟩ := c.inverse q hq q ha
  have hc : extChartAt I q =ᶠ[𝓝 q] f ∘ c.e := by
    filter_upwards [c.open_source.mem_nhds hq,
      (c.smooth hq).continuousAt.preimage_mem_nhds (ho.mem_nhds hm)] with z hz hU
    simpa only [Function.comp_apply,c.e.left_inv hz] using (he _ (c.e.map_source hz) hU).2.symm
  have H := hc.mfderiv_eq (I := I) (I' := 𝓘(ℝ,E))
  have hd := ((hf.contDiffAt (ho.mem_nhds hm)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_comp _ hd ((c.smooth hq).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at H
  intro v w hv
  apply (chartD_invertible I ha).injective
  rw [chartD,H]
  exact congrArg (fderiv ℝ f (c.e q)) hv

theorem invertible [IsManifold I 1 M] [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 4) (hq : q ∈ c.e.source) :
    (mfderiv I A c.e q).IsInvertible := by
  let L := mfderiv I A c.e q
  letI := tangent_finite I q
  letI : T2Space (TangentSpace I q) := inferInstanceAs (T2Space E)
  letI : T2Space (TangentSpace A (c.e q)) := inferInstanceAs (T2Space Model)
  letI := tangent_finite A (c.e q)
  have he : finrank ℝ (TangentSpace I q) = finrank ℝ (TangentSpace A (c.e q)) := by
    simp [tangent_finrank,hdim,Model,X,finrank_prod]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) he).mp (c.injective hq)
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨c.injective hq,hs⟩).toContinuousLinearEquiv,rfl⟩

theorem time_derivative (hq : q ∈ c.e.source) (v : TangentSpace I q) :
    (mfderiv I A c.e q v : Model).1 = mvfderiv I t q v := by
  have he : (Prod.fst : Model → ℝ) ∘ c.e =ᶠ[𝓝 q] t :=
    mem_of_superset (c.open_source.mem_nhds hq) c.time
  have hd := he.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  have hL : MDifferentiableAt A 𝓘(ℝ,ℝ) (Prod.fst : Model → ℝ) (c.e q) :=
    (ContinuousLinearMap.fst ℝ ℝ X).differentiableAt.mdifferentiableAt
  rw [mfderiv_comp _ hL ((c.smooth hq).mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
  have hf : fderiv ℝ (Prod.fst : Model → ℝ) (c.e q) = ContinuousLinearMap.fst ℝ ℝ X :=
    (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.fderiv
  erw [hf] at hd
  exact DFunLike.congr_fun hd v

theorem time_velocity [FiniteDimensional ℝ E] [IsManifold I 1 M] (hq : q ∈ c.e.source)
    (hg : SmoothMetric I g) (ht : clockSquare I g t q < 0) :
    (mfderiv I A c.e q (normalVelocity I g t q) : Model).1 = 1 :=
  (c.time_derivative hq _).trans (hg.normalVelocity_clock ht)

end ClockChart
end Curvature.Temporal
