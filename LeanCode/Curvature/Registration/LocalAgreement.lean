import Curvature.Registration.Pair
import Curvature.Registration.HitLabels
import Curvature.Registration.HitTangency
import Curvature.Registration.ProductIsometry
import Curvature.Introduction.Development.Cuts.Basic

/-!
# Local clock comparison by normal segments

Theorem 138.4, `st:P0-match:causal:local`. Agreement on the open
interval extends to both endpoints by continuity in the fixed normal
labels. The isomorphism of cuts goes from the second development to
the first. No point at an unattained upper endpoint is used.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Development
open Registration.WaveHit
open TimeCut (leafCharts leafManifold)
open Harmonic (X)
open Temporal (Leaf)
open Einstein.Cap (Half)

local notation "S" => 𝓘(ℝ,X)
local notation "I" => (𝓡∂ 4)

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    [ChartedSpace Half M] [ChartedSpace Half M']
    [IsManifold I ∞ M] [IsManifold I ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I M'}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I J' g' t' ι' F')
    {a : ℝ}


theorem local_agreement (hd : d.Smooth) (had : d.Admissible)
    (hd' : d'.Smooth) (had' : d'.Admissible) (ha : 0 < a)
    (hj : Icc 0 a ⊆ J.carrier) (hj' : Icc 0 a ⊆ J'.carrier) (hP : D.P 1 < ⊤) :
    ∃ δ ∈ Ioo (0:ℝ) a, ∀ r ∈ Icc 0 δ,
      d.product.metric r = d'.product.metric r ∧ ∀ x, d.product.rate x r = d'.product.rate x r := by
  obtain ⟨b,w,h,h'⟩ := registration d d' hd had hd' had' ha hj hj' hP
  have he := open_products d d' h h' hd' (h.hit_time h' hd hd' had)
  have hw : w < a := h.width.trans_le h.time
  have hc : Icc (0:ℝ) w ⊆ closure (Ioo 0 w) := (closure_Ioo h.positive.ne).ge
  exact ⟨w,⟨h.positive,hw⟩,d.product.coefficients_closure d'.product d.space d'.space
    ((Icc_subset_Icc_right hw.le).trans hj) ((Icc_subset_Icc_right hw.le).trans hj')
    Ioo_subset_Icc_self hc he⟩

/-- Smoothness of both normal products through their faces and the
isometric diffeomorphism determined by the common clock and labels. -/
def LabelComparison (K : Time.Forward) (h : K.carrier ⊆ J.carrier)
    (h' : K.carrier ⊆ J'.carrier) : Prop :=
  let A := TimeCut.restrict d.space (K := K.toDomain) h
  let B := TimeCut.restrict d'.space (K := K.toDomain) h'
  letI := A.charts
  letI := A.manifold
  letI := B.charts
  letI := B.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) h
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) h
  letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) h'
  letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) h'
  let d₁ := d.restrict (K := K) h
  let d₂ := d'.restrict (K := K) h'
  Temporal.ProductConclusion I (A.metric g) K.toDomain (TimeCut.restricted t K.toDomain)
    ⟨0,K.zero⟩ (d.cutInitial K) (d.product.restrict (K := K.toDomain) h) ∧
  Temporal.ProductConclusion I (B.metric g') K.toDomain (TimeCut.restricted t' K.toDomain)
    ⟨0,K.zero⟩ (d'.cutInitial K) (d'.product.restrict (K := K.toDomain) h') ∧
  ∃ ψ : Isomorphism d₂ d₁,
    ∀ q, ψ.map q = d₁.product.homeo (d₂.product.homeo.symm q)

theorem label_comparison (K : Time.Forward) (h : K.carrier ⊆ J.carrier)
    (h' : K.carrier ⊆ J'.carrier) (hd : d.Smooth) (hd' : d'.Smooth)
    (he : ∀ r ∈ interior K.carrier, d.product.metric r = d'.product.metric r ∧
      ∀ x, d.product.rate x r = d'.product.rate x r) :
    d.LabelComparison d' K h h' := by
  let A := TimeCut.restrict d.space (K := K.toDomain) h
  let B := TimeCut.restrict d'.space (K := K.toDomain) h'
  letI := A.charts
  letI := A.manifold
  letI := B.charts
  letI := B.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) h
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) h
  letI := leafCharts (t := t') (K := K.toDomain) (J := J'.toDomain) h'
  letI := leafManifold (t := t') (K := K.toDomain) (J := J'.toDomain) h'
  let d₁ := d.restrict (K := K) h
  let d₂ := d'.restrict (K := K) h'
  obtain ⟨ψ,hψ⟩ := d.product_isometry d' K h h' hd hd' he
  refine ⟨d₁.smooth_product (d.smooth_restrict h hd),
    d₂.smooth_product (d'.smooth_restrict h' hd'),ψ,fun q => ?_⟩
  obtain ⟨⟨s,x⟩,rfl⟩ := d₂.product.homeo.surjective q
  rw [d₂.product.homeo.symm_apply_apply]
  exact hψ s x

theorem local_comparison (hd : d.Smooth) (had : d.Admissible) (hd' : d'.Smooth)
    (had' : d'.Admissible) {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hj : J.carrier = Ico 0 u) (hj' : J'.carrier = Ico 0 v) (hP : D.P 1 < ⊤) :
    ∃ δ ∈ Ioo (0:ℝ) (min u v), ∃ K : Time.Forward, K.carrier = Icc 0 δ ∧
      ∃ (h : K.carrier ⊆ J.carrier) (h' : K.carrier ⊆ J'.carrier), d.LabelComparison d' K h h' := by
  have ha := half_pos (lt_min hu hv)
  have hl := half_lt_self (lt_min hu hv)
  have h₁ : Icc 0 (min u v/2) ⊆ J.carrier := hj.symm ▸ Icc_subset_Ico_right (lt_min_iff.mp hl).1
  have h₂ : Icc 0 (min u v/2) ⊆ J'.carrier := hj'.symm ▸ Icc_subset_Ico_right (lt_min_iff.mp hl).2
  obtain ⟨δ,hδ,he⟩ := d.local_agreement d' hd had hd' had' ha h₁ h₂ hP
  let b : J := ⟨δ,h₁ ⟨hδ.1.le,hδ.2.le⟩⟩
  let K := Time.Forward.closedPrefix b hδ.1
  have h : K.carrier ⊆ J.carrier := (Icc_subset_Icc_right hδ.2.le).trans h₁
  have h' : K.carrier ⊆ J'.carrier := (Icc_subset_Icc_right hδ.2.le).trans h₂
  exact ⟨δ,⟨hδ.1,hδ.2.trans hl⟩,K,rfl,h,h',
    d.label_comparison d' K h h' hd hd' (fun r hr => he r (interior_subset hr))⟩

end Curvature.Development
