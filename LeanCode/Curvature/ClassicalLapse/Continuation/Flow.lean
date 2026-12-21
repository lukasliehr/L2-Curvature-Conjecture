import Curvature.ClassicalLapse.Continuation.Comparison
import Curvature.ClassicalLapse.Continuation.Initial
import Curvature.ClassicalLapse.KineticBound

/-!
# Applying the kinetic bound in the original labels

The half-open interval is retained as a subset of the original
clock domain. This keeps all three functions unchanged and makes
no use of an estimate at an additional terminal cap.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Development
open Harmonic (X)
open Temporal (Leaf)
open ClassicalLapse (tensorSize tensor_size_top flow_comparison EndData)
local notation "S" => 𝓘(ℝ,X)
universe u
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData.{u}} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F) {b b' κ r : ℝ}

open ClassicalLapse (InitialCharts m₀)
open Tensor (ofFormField)

private theorem tensor_eq {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {g g' k k' : BilinearField S Y} (hg : IsRiemannian S g) (hg' : IsRiemannian S g')
    (he : g = g') (hk : k = k') :
    hg.tensorL2 (ofFormField k) = hg'.tensorL2 (ofFormField k') := by
  subst g' k'
  rfl

theorem label_initial :
    (d.product.riemannian d.space ⟨0,J.zero⟩).tensorL2
      (ofFormField (d.product.second d.space 0)) = D.metric.tensorL2 (ofFormField D.k) :=
  tensor_eq _ _ d.initial_metric d.initial_second

def kineticFlow (hd : d.Smooth) (P : EndData D) (hb : 0 < b)
    (hJ : Ico 0 b ⊆ J.carrier) : ClassicalLapse.Kinetic.Flow D.M b := by
  letI := P.noncompact
  let σ := fun s (hs : s ∈ Ico 0 b) => (⟨s,hJ hs⟩ : J)
  refine {
    pos := hb
    g := d.product.metric
    k := d.product.second d.space
    n := d.labelLapse
    metric := fun s hs => d.product.riemannian d.space (σ s hs)
    regular := fun s hs => (d.labelledDatum (σ s hs)).k_regular
    symmetric := fun s hs => (d.labelledDatum (σ s hs)).symmetric
    joint := ?_
    smooth := fun s hs => d.labelSmooth hd (σ s hs)
    range := fun s hs => d.labelRange hd (σ s hs)
    evolution := fun s hs x v w => (d.labelEvol hd (σ s hs) x v w).mono hJ
    second := fun s hs x v w => (d.labelSecond (σ s hs) x v w).mono hJ
    momentum := fun s hs x => (d.labelConstraints (σ s hs) x).2.1
    subharmonic := ?_
    complete := d.label_complete ⟨0,J.zero⟩
    volume := fun s hs => d.volume_eq (σ s hs) ⟨0,J.zero⟩ }
  · intro χ hχ i j
    obtain ⟨hg,hk,_⟩ := d.labelJoint hd χ hχ i j
    exact ⟨hg.mono (prod_mono hJ Subset.rfl),hk.mono (prod_mono hJ Subset.rfl)⟩
  · intro s hs x
    refine le_trans ?_ (d.maximal_lapse (σ s hs) x).ge
    exact mul_nonneg (d.labelRange hd (σ s hs) x).1.le (sq_nonneg _)

variable {P : EndData D} (hd : d.Smooth) (C : InitialCharts P)
    (hb : 0 < b) (hJ : Ico 0 b ⊆ J.carrier) {A : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hA : ∀ j, 0 ≤ A j)
    (hk : ∀ s : J, s.val < b → tensorSize (d.product.riemannian d.space s) ⊤
      (ofFormField (d.product.second d.space s.val)) ≤ ENNReal.ofReal κ)
    (hp : ∀ s : J, s.val < b → ∀ j, (d.labelledDatum s).P j ≤ ENNReal.ofReal (A j))

include hd C hb hJ hκ hA hk hp

theorem label_kinetic (s : J) (hs : s.val < b) :
    (d.product.riemannian d.space s).tensorL2 (ofFormField (d.product.second d.space s.val)) ≤
      ENNReal.ofReal (m₀ D + s.val * A 0) := by
  let W := d.kineticFlow hd P hb hJ
  have he : (W.metric 0 W.zero).tensorL2 (ofFormField (W.k 0)) =
      D.metric.tensorL2 (ofFormField D.k) := d.label_initial
  have hh (r) (hr : r ∈ Ico 0 b) :
      (W.metric r hr).tensorL2 ((W.metric r hr).ricciJetTensor 0) ≤ ENNReal.ofReal (A 0) := by
    have hu := hp ⟨r,hJ hr⟩ hr.2 0
    rw [MaximalData.P_zero] at hu
    exact le_self_add.trans hu
  have hv := W.kinetic_bound P.atlas P.compact P.target P.radius
    (fun r hr => d.end_comparison hd P hb hJ hκ hk hr.1 hr.2)
    (he.trans_lt C.initial_finite) (hA 0) hh (show s.val ∈ Ico 0 b from ⟨J.nonneg s.property,hs⟩)
  rw [he] at hv
  exact hv

theorem label_packet (s : J) (hs : s.val < b) (j : ℕ) :
    ClassicalLapse.packetAt (d.product.riemannian d.space s) (d.labelledDatum s).k_regular j ≤
      ENNReal.ofReal (m₀ D + b*A 0 + A j) := by
  rw [ENNReal.ofReal_add (add_nonneg (ClassicalLapse.m₀_nonneg D)
    (mul_nonneg hb.le (hA _))) (hA j)]
  exact add_le_add ((d.label_kinetic hd C hb hJ hκ hA hk hp s hs).trans
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.le (hA 0)))))
      (hp s hs j)

end Curvature.Development
