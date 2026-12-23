import Curvature.ClassicalLapse.NormalData
import Curvature.Registration.CommonStrip

/-!
# Matching the old development with the supplier

For `st:fd198-1:attach-collar`, step 1. The old development is cut to a closed interval starting
at `s` and translated to time zero. Its initial data are the data of the leaf at `s` in the
original labels, which are the data of the supplier. The comparison on the common strip gives the
same metric and lapse in the labels. The finiteness of the first intrinsic size is only used for
the supplier, and the old development is only used on the closed interval.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Temporal (Leaf shiftedClock shiftedCharts shiftedManifold)
open TimeCut (Cut restricted leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)
local notation "R" => (𝓡∂ 4)

variable {D : MaximalData} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    (d : Development D I J g t ι F)
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M'] {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]

set_option maxHeartbeats 900000 in
/-- The metric and the lapse of the old development and of the supplier agree in the labels. -/
theorem matching (hd : d.Smooth) (ha : d.Admissible) (s w : J) (hsw : s.val < w.val)
    (d' : Development (d.labelledDatum s) I' J' g' t' ι' F') (hd' : d'.Smooth)
    (ha' : d'.Admissible) (hP : ∀ r r' : J', r.val < r'.val → (d'.datum r).P 1 < ⊤)
    {v : ℝ} (hv : v ∈ Icc s.val w.val) (hv' : v-s.val ∈ J'.carrier) :
    d.product.metric v = d'.product.metric (v-s.val) ∧
      ∀ x : D.M, lapse I g t (F (v,x)) = lapse I' g' t' (F' (v-s.val,x)) := by
  letI : MeasurableSpace M' := borel M'
  letI : BorelSpace M' := ⟨rfl⟩
  let K := Time.Domain.closedInterval hsw
  let hK : K.carrier ⊆ J.carrier := J.connected.out s.property w.property
  let hs : IsLeast K.carrier s.val := isLeast_Icc hsw.le
  let C := TimeCut.restrict d.space (K := K) hK
  letI := C.charts
  letI := C.manifold
  letI := leafCharts (t := t) (K := K) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K) (J := J.toDomain) hK
  letI := shiftedCharts (t := restricted t K) hs
  letI := shiftedManifold (t := restricted t K) hs
  letI : MeasurableSpace (Cut t K) := borel (Cut t K)
  letI : BorelSpace (Cut t K) := ⟨rfl⟩
  obtain ⟨ι₁,G,d₁,hd₁,-,-,hG,-,ha₁⟩ := d.shift (D' := d.labelledDatum s) hd K hK (s := s) hs
    (d.slice s) (d.product.metric_pullback d.space s).symm
    (d.product.second_pullback d.space s).symm
  let L := K.rebase hs
  have hr : v-s.val ∈ L.carrier := by
    change s.val+(v-s.val) ∈ Icc s.val w.val
    rwa [add_sub_cancel]
  let τ : L := ⟨_,hr⟩
  have hτ : s.val+τ.val = v := add_sub_cancel s.val v
  have he (x : D.M) : (G (τ.val,x)).val = F (s.val+τ.val,x) :=
    (hG τ x).trans (congrArg (fun y => F (s.val+τ.val,y)) ((d.slice s).symm_apply_apply x))
  let B := C.temporalSpace d.space hK
  let T := (C.cutMap d.space d.product hK).trans (B.shiftMap hs)
  have h₁ : d₁.product.metric τ.val = d.product.metric (s.val+τ.val) :=
    (d.label_cut_fields d₁.space d₁.product T τ he).1
  have h₂ (x : D.M) : lapse R (C.metric g) (shiftedClock (restricted t K) s.val) (G (τ.val,x)) =
      lapse I g t (F (s.val+τ.val,x)) :=
    (B.shifted_lapse s.val (G (τ.val,x))).trans
      ((C.lapse d.space.slab.metric d.space.slab.clock _).trans (congrArg (lapse I g t) (he x)))
  have hf : d₁.CommonFiniteness d' := fun r hr ⟨r',hr',hlt⟩ =>
    .inr (.inl (hP ⟨r,hr.2⟩ ⟨r',hr'.2⟩ hlt))
  have hc := d₁.common_product d' hd₁ (ha₁ ha) hd' ha' hf (v-s.val) ⟨hr,hv'⟩
  rw [hτ] at h₁ h₂
  exact ⟨h₁.symm.trans hc.1,fun x => (h₂ x).symm.trans (hc.2 x)⟩

end Curvature.Terminal.Collar
