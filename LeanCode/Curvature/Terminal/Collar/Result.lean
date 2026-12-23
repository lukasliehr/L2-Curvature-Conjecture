import Curvature.Terminal.Collar.Attach
import Curvature.Terminal.Collar.Copy
import Curvature.Terminal.Collar.Matching

/-!
# Joining one old development to one supplied collar

Lemma `st:fd198-1:attach-collar`. The old development is defined on `[0,e)` or `[0,e]`, and the
supplier starts from the data of its leaf at `s` in the original labels, on `[0,a]`. Only the
supplier is assumed to have a finite first intrinsic size before `a`. For `e < c < s+a` the
original datum has a smooth admissible development on `[0,c]`, in any spacetime universe. The
identification of the leaves by the labels is an isometry which preserves the second forms, to the
old leaf before `e` and to the supplied leaf after `s`. The old development is never used at `e`.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open Propagation (CutDevelopment)
open ShiftedMetric (model)
open Temporal (Leaf Parametrization)

universe u w

local notation "S₃" => 𝓘(ℝ,X)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

variable {D : MaximalData.{u}} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M] {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J.toDomain t s)]
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M'] {J' : Time.Forward} {g' : BilinearField I' M'}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold 𝓘(ℝ,X) ∞ (Leaf J'.toDomain t' s)]

/-- Lemma `st:fd198-1:attach-collar`. The product of the new development is `P.F`, and
`P.dev.slice v x` is its point `P.F (v,x)` as a point of the leaf. -/
theorem attach_collar (d : Development D I J g t ι F) (hd : d.Smooth) (ha : d.Admissible)
    {e : ℝ} (hJ : J.carrier = Ico 0 e ∨ J.carrier = Icc 0 e) (s : J) (hs : 0 < s.val)
    (hse : s.val < e) {a c : ℝ} (hec : e < c) (hca : c < s.val+a)
    (hJ' : J'.carrier = Icc 0 a) (d' : Development (d.labelledDatum s) I' J' g' t' ι' F')
    (hd' : d'.Smooth) (ha' : d'.Admissible)
    (hP : ∀ r : J', r.val < a → (d'.datum r).P 1 < ⊤) :
    ∃ P : CutDevelopment.{u,w} D c,
      (∀ v : P.J, v.val < e → ∃ (r : J)
        (φ : Leaf P.J.toDomain P.t v ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ Leaf J.toDomain t r), r.val = v.val ∧
        (∀ x : D.M, φ (P.dev.slice v x) = d.slice r x) ∧
        inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ
            (inducedField 𝓘(ℝ,X) I (Temporal.inclusion J.toDomain t r) g) =
          inducedField 𝓘(ℝ,X) (𝓡∂ 4) (Temporal.inclusion P.J.toDomain P.t v) P.g ∧
        inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ (d.space.spacelike r).k = (P.dev.space.spacelike v).k) ∧
      ∀ v : P.J, s.val < v.val → ∃ (r : J')
        (φ : Leaf P.J.toDomain P.t v ≃ₘ^∞⟮𝓘(ℝ,X),𝓘(ℝ,X)⟯ Leaf J'.toDomain t' r),
        r.val = v.val-s.val ∧ (∀ x : D.M, φ (P.dev.slice v x) = d'.slice r x) ∧
        inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ
            (inducedField 𝓘(ℝ,X) I' (Temporal.inclusion J'.toDomain t' r) g') =
          inducedField 𝓘(ℝ,X) (𝓡∂ 4) (Temporal.inclusion P.J.toDomain P.t v) P.g ∧
        inducedField 𝓘(ℝ,X) 𝓘(ℝ,X) φ (d'.space.spacelike r).k =
          (P.dev.space.spacelike v).k := by
  have hsub : Ico 0 e ⊆ J.carrier := by
    rcases hJ with h|h <;> rw [h]
    exact Ico_subset_Icc_self
  have hsub' : Icc 0 (c-s.val) ⊆ J'.carrier := by
    rw [hJ']
    exact Icc_subset_Icc_right (by linarith)
  have L₁ : Labelled I g J.toDomain t F := labelled_of d hd ha
  have L₂ : Labelled (N := D.M) I' g' J'.toDomain t' F' :=
    labelled_of (D := d.labelledDatum s) d' hd' ha'
  have Q : Parametrization (N := D.M) I' g' J'.toDomain t' F' := d'.product
  have hfin (r r' : J') (h : r.val < r'.val) : (d'.datum r).P 1 < ⊤ :=
    hP r (h.trans_le (hJ'.subset r'.property).2)
  have hmatch (v : ℝ) (hv : v ∈ Ioo s.val e) := by
    have hw : (v+e)/2 ∈ J.carrier := hsub ⟨by linarith [hv.1],by linarith [hv.2]⟩
    exact matching d hd ha s ⟨_,hw⟩ (by change s.val < (v+e)/2; linarith [hv.1,hv.2]) d' hd' ha'
      hfin (v := v) ⟨hv.1.le,by change v ≤ (v+e)/2; linarith [hv.2]⟩
      (hsub' ⟨sub_nonneg.mpr hv.1.le,by linarith [hv.2]⟩)
  obtain ⟨G,L,h₁,h₂⟩ := attach L₁ L₂ hs hse hec hsub hsub' (fun v hv => (hmatch v hv).1)
    fun v hv => (hmatch v hv).2
  have h₀ := h₁ 0 ⟨le_rfl,hs.trans hse⟩
  have dev := L.development (D := D) (h₀.1.trans d.initial_metric) (h₀.2.trans d.initial_second)
  obtain ⟨P,hP'⟩ := cut_copy.{u,w} dev L.product.clock L.ends (c := c) rfl
  refine ⟨P,fun v hv => ?_,fun v hv => ?_⟩
  · have hv₀ := P.carrier.subset v.property
    have hr : v.val ∈ J.carrier := hsub ⟨hv₀.1,hv⟩
    obtain ⟨hm,hk⟩ := hP' v ⟨v.val,hv₀⟩ rfl
    obtain ⟨hm',hk'⟩ := h₁ v.val ⟨hv₀.1,hv⟩
    exact ⟨⟨v.val,hr⟩,leafMap d.space d.product P.dev.space P.dev.product v ⟨v.val,hr⟩,rfl,
      leafMap_map d.space d.product P.dev.space P.dev.product v ⟨v.val,hr⟩,
      leafMap_metric (hm.trans hm'),leafMap_second (hk.trans hk')⟩
  · have hv₀ := P.carrier.subset v.property
    have hr : v.val-s.val ∈ J'.carrier := hsub' ⟨sub_nonneg.mpr hv.le,sub_le_sub_right hv₀.2 _⟩
    obtain ⟨hm,hk⟩ := hP' v ⟨v.val,hv₀⟩ rfl
    obtain ⟨hm',hk'⟩ := h₂ v.val ⟨hv,hv₀.2⟩
    exact ⟨⟨_,hr⟩,leafMap d'.space Q P.dev.space P.dev.product v ⟨_,hr⟩,rfl,
      leafMap_map d'.space Q P.dev.space P.dev.product v ⟨_,hr⟩,
      leafMap_metric (hm.trans hm'),leafMap_second (hk.trans hk')⟩

end Curvature.Terminal.Collar
