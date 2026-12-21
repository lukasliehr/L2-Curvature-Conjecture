import Curvature.Registration.CoreRegion.Speed
import Curvature.Registration.CoreMatch
import Curvature.Registration.IntegratedLapse

/-!
# Hitting both normal segments over the compact cap

For `st:fd217-1:registration`, use an open neighbourhood whose images
contain the preceding target segments. The integrated lapse bound
then ensures an interior hit for each positive time below it.
-/

open Filter MeasureTheory Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.WaveHit
open Harmonic (X)
open Temporal (Leaf)

local notation "S" => 𝓘(ℝ,X)
variable {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [IsManifold I ∞ M] [IsManifold I' ∞ M']
    [T2Space M] [SecondCountableTopology M] [T2Space M'] [SecondCountableTopology M']
    {D : MaximalData} {J J' : Time.Forward} {g : BilinearField I M} {g' : BilinearField I' M'}
    {t : M → ℝ} {t' : M' → ℝ} {ι : D.M → M} {ι' : D.M → M'}
    {F : ℝ × D.M → M} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]
    [∀ s : J', ChartedSpace X (Leaf J'.toDomain t' s)]
    [∀ s : J', IsManifold S ∞ (Leaf J'.toDomain t' s)]
    (d : Development D I J g t ι F) (d' : Development D I' J' g' t' ι' F')
    {e : OpenPartialHomeomorph M M'} {a b s : ℝ} {K : Set D.M}

include d d'

/-- The extra domain condition is required at the hitting point only.
It suffices to obtain it on a uniform tube by `core_region`. -/
theorem core_hit (he : Match I I' g g' t t' ι ι' a e)
    (hu : ∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1) {x : D.M}
    (hb : 0 < b) (hJ : Icc 0 b ⊆ J.carrier) (hs : 0 < s)
    (hl : s < ∫ v in Icc (0:ℝ) b, d.product.rate x v)
    (hseg : ∀ u ∈ Icc 0 b, F (u,x) ∈ e.source ∧
        ∀ v ∈ Icc 0 (t' (e (F (u,x)))), F' (v,d'.product.label (e (F (u,x)))) ∈ e.target) :
    Hit I I' g g' t t' ι ι' F F' a b s x := by
  let f := fun v => t' (e (F (v,x)))
  obtain ⟨hc,_,hle⟩ := clock_segment d d' he hu hb.le hJ (fun v hv => (hseg v hv).1)
  have hz : f 0 = 0 := by
    have hh := (hseg 0 (left_mem_Icc.mpr hb.le)).1
    rw [d.initial] at hh
    unfold f
    rw [d.initial,he.labels x hh,d'.initial_clock]
  have h₀ : f 0 < s := hz.trans_lt hs
  have h₁ : s < f b := hl.trans_le hle
  obtain ⟨r,hr,heq⟩ := intermediate_value_Icc hb.le hc (show s ∈ Icc (f 0) (f b) from
    ⟨h₀.le,h₁.le⟩)
  have hr' : r ∈ Ioo (0:ℝ) b := by
    change f r = s at heq
    exact ⟨hr.1.lt_of_ne (fun h => h₀.ne ((congrArg f h).trans heq)),
      hr.2.lt_of_ne (fun h => h₁.ne (heq.symm.trans (congrArg f h)))⟩
  let q := e (F (r,x))
  have hq : t' q = s := heq
  have eq := d'.product.homeo.apply_symm_apply q
  rw [d'.inverse_product] at eq
  refine ⟨r,hr',d'.product.label q,e,he,fun v hv =>
    (hseg v ⟨hv.1,hv.2.trans hr.2⟩).1,?_,?_⟩
  · intro v hv
    exact (hseg r hr).2 v ⟨hv.1,hv.2.trans_eq hq.symm⟩
  · change q = F' (s,d'.product.label q)
    rw [← hq]
    exact eq.symm

/-- A single positive upper endpoint works in both orders. -/
theorem core_width (he : Match I I' g g' t t' ι ι' a e)
    (hK : IsCompact K) (hi : ∀ x ∈ K, ι x ∈ e.source) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
    Icc 0 b ⊆ J.carrier → Icc 0 b ⊆ J'.carrier →
    (∀ p, t p ∈ Icc 0 a → lapse I g t p ≤ 1) →
    (∀ p, t' p ∈ Icc 0 a → lapse I' g' t' p ≤ 1) →
    ∀ x ∈ K, ∀ s : ℝ, 0 < s →
    (s < ∫ v in Icc (0:ℝ) b, d.product.rate x v) →
    (s < ∫ v in Icc (0:ℝ) b, d'.product.rate x v) →
    Hit I I' g g' t t' ι ι' F F' a b s x ∧ Hit I' I g' g t' t ι' ι F' F a b s x := by
  have ht (x : D.M) (hx : x ∈ K) : ι' x ∈ e.target := by
    rw [← he.labels x (hi x hx)]
    exact e.map_source (hi x hx)
  obtain ⟨c,hc,h⟩ := core_region d d' hK he hi
  obtain ⟨c',hc',h'⟩ := core_region d' d hK he.symm ht
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro b hb hbc hJ hJ' hu hu' x hx s hs hl hl'
  exact ⟨core_hit d d' he hu' hb hJ hs hl (h b (lt_min_iff.mp hbc).1 hJ x hx),
    core_hit d' d he.symm hu hb hJ' hs hl' (h' b (lt_min_iff.mp hbc).2 hJ' x hx)⟩

end Curvature.Registration.WaveHit
