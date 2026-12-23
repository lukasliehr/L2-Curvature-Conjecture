import Curvature.Bel.Region.Shape
import Curvature.Optical.ClosedData.Germs

/-!
# Calculus of fields with local smooth extensions

For `st:fd040-2:normal-product`. A field on a set `O` of `ℝ × ℝ³` is smooth if it has a smooth
extension near every point of `O`. These fields are closed under the usual operations. Their
derivatives within `O` are again of this kind and do not depend on the extensions. A field on an
open set or on a closed time interval times `ℝ³` is of this kind if and only if it is smooth on
this set.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Bel.ChartSmooth

variable {F G W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set ChartPoint}
  {f : ChartPoint → F} {h : ChartPoint → G} {z : ChartPoint}

theorem of_smooth (hf : ContDiff ℝ ∞ f) : ChartSmooth O f := fun z _ =>
  ⟨f,univ,isOpen_univ,mem_univ z,hf.contDiffOn,fun _ _ => rfl⟩

theorem const (c : F) : ChartSmooth O fun _ => c := of_smooth contDiff_const

theorem of_open (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) : ChartSmooth O f := fun _ hz =>
  ⟨f,O,hO,hz,hf,fun _ _ => rfl⟩

theorem congr (hf : ChartSmooth O f) {f' : ChartPoint → F} (he : EqOn f' f O) :
    ChartSmooth O f' := fun z hz => by
  obtain ⟨g,D,ho,hd,hg,hs⟩ := hf z hz
  exact ⟨g,D,ho,hd,hg,fun y hy => (hs hy).trans (he hy.1).symm⟩

theorem mono (hf : ChartSmooth O f) {O' : Set ChartPoint} (hs : O' ⊆ O) : ChartSmooth O' f :=
  fun z hz => by
    obtain ⟨g,D,ho,hd,hg,he⟩ := hf z (hs hz)
    exact ⟨g,D,ho,hd,hg,fun y hy => he ⟨hs hy.1,hy.2⟩⟩

theorem pair (hf : ChartSmooth O f) (hh : ChartSmooth O h) :
    ChartSmooth O fun z => (f z,h z) := fun z hz => (hf z hz).pair (hh z hz)

theorem map (hf : ChartSmooth O f) {u : F → W} (hu : ContDiff ℝ ∞ u) :
    ChartSmooth O fun z => u (f z) := fun z hz => (hf z hz).smooth_comp hz hu

theorem mapOn (hf : ChartSmooth O f) {u : F → W} {D : Set F} (ho : IsOpen D)
    (hu : ContDiffOn ℝ ∞ u D) (hm : ∀ z ∈ O, f z ∈ D) : ChartSmooth O fun z => u (f z) :=
  fun z hz => (hf z hz).postcomp hz ho (hm z hz) hu

theorem add {f' : ChartPoint → F} (hf : ChartSmooth O f) (hf' : ChartSmooth O f') :
    ChartSmooth O fun z => f z + f' z := (hf.pair hf').map (contDiff_fst.add contDiff_snd)

theorem sub {f' : ChartPoint → F} (hf : ChartSmooth O f) (hf' : ChartSmooth O f') :
    ChartSmooth O fun z => f z - f' z := (hf.pair hf').map (contDiff_fst.sub contDiff_snd)

theorem neg (hf : ChartSmooth O f) : ChartSmooth O fun z => -f z := hf.map contDiff_neg

theorem smul {a : ChartPoint → ℝ} (ha : ChartSmooth O a) (hf : ChartSmooth O f) :
    ChartSmooth O fun z => a z • f z := (ha.pair hf).map (contDiff_fst.smul contDiff_snd)

theorem mul {a b : ChartPoint → ℝ} (ha : ChartSmooth O a) (hb : ChartSmooth O b) :
    ChartSmooth O fun z => a z * b z := (ha.pair hb).map (contDiff_fst.mul contDiff_snd)

theorem sum {ι : Type*} (S : Finset ι) {u : ι → ChartPoint → F}
    (hu : ∀ i ∈ S, ChartSmooth O (u i)) : ChartSmooth O fun z => ∑ i ∈ S, u i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (O := O) (0:F)
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self i S)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem inv {a : ChartPoint → ℝ} (ha : ChartSmooth O a) (h₀ : ∀ z ∈ O, a z ≠ 0) :
    ChartSmooth O fun z => (a z)⁻¹ := fun z hz => (ha z hz).inv hz (h₀ z hz)

/-- Evaluation of a field of linear maps on a vector field. -/
theorem eval {L : ChartPoint → F →L[ℝ] W} (hL : ChartSmooth O L) (hf : ChartSmooth O f) :
    ChartSmooth O fun z => L z (f z) := (hL.pair hf).map isBoundedBilinearMap_apply.contDiff

theorem deriv (hf : ChartSmooth O f) (hu : UniqueDiffOn ℝ O) :
    ChartSmooth O (fderivWithin ℝ f O) := fun z hz => (hf z hz).derivative hu

/-- Derivatives in the direction of a smooth field are smooth. -/
theorem along (hf : ChartSmooth O f) (hu : UniqueDiffOn ℝ O) {v : ChartPoint → ChartPoint}
    (hv : ChartSmooth O v) : ChartSmooth O fun z => fderivWithin ℝ f O z (v z) :=
  (hf.deriv hu).eval hv

theorem diff (hf : ChartSmooth O f) (hz : z ∈ O) : DifferentiableWithinAt ℝ f O z :=
  (hf.smoothOn z hz).differentiableWithinAt (by simp)

theorem has (hf : ChartSmooth O f) (hz : z ∈ O) :
    HasFDerivWithinAt f (fderivWithin ℝ f O z) O z := (hf.diff hz).hasFDerivWithinAt

/-- The derivative within the set is the derivative of any local extension. -/
theorem deriv_extension (hu : UniqueDiffOn ℝ O) (hz : z ∈ O) {g : ChartPoint → F}
    {D : Set ChartPoint} (ho : IsOpen D) (hd : z ∈ D) (hg : ContDiffOn ℝ ∞ g D)
    (he : EqOn g f (O ∩ D)) : fderivWithin ℝ f O z = fderiv ℝ g z := by
  have h := ((hg.contDiffAt (ho.mem_nhds hd)).differentiableAt (by simp)).hasFDerivAt
  refine (h.hasFDerivWithinAt.congr_of_eventuallyEq ?_ (he ⟨hz,hd⟩).symm).fderivWithin (hu z hz)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hd)] with y hy hD
  exact (he ⟨hy,hD⟩).symm

/-- An identity between smooth fields extends from the interior. -/
theorem extend_identity {f' : ChartPoint → F} (hf : ChartSmooth O f) (hf' : ChartSmooth O f')
    (hd : O ⊆ closure (interior O)) (he : EqOn f f' (interior O)) : EqOn f f' O := by
  intro z hz
  haveI : (𝓝[interior O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd hz)
  have h₁ := ((hf.smoothOn z hz).continuousWithinAt.mono interior_subset).tendsto
  have h₂ := ((hf'.smoothOn z hz).continuousWithinAt.mono interior_subset).tendsto
  exact tendsto_nhds_unique (h₁.congr' (eventually_nhdsWithin_of_forall he)) h₂

/-- The derivatives are determined by the values in the interior. -/
theorem deriv_unique {f' : ChartPoint → F} (hf : ChartSmooth O f) (hf' : ChartSmooth O f')
    (hu : UniqueDiffOn ℝ O) (hd : O ⊆ closure (interior O)) (he : EqOn f f' (interior O)) :
    EqOn (fderivWithin ℝ f O) (fderivWithin ℝ f' O) O := by
  refine extend_identity (hf.deriv hu) (hf'.deriv hu) hd fun z hz => ?_
  exact fderivWithin_congr (hf.extend_identity hf' hd he)
    (hf.extend_identity hf' hd he (interior_subset hz))

end Curvature.Bel.ChartSmooth
