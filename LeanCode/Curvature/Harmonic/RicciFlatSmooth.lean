import Curvature.Harmonic.RegularityStep
import Curvature.Harmonic.SmoothLimit

/-!
# Smoothness of weak harmonic Ricci-flat limits

Lemma 17.32 (`sc:harmonic:ricci-flat-smooth`). The open region of
agreement is allowed to shrink at each integer order. Classical recovery
then uses continuity of the given metric, without changing its values.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.RicciCoordinates
variable {Ω V : Region₃} {Λ : ℝ} {g : X 3 → Mat 3} {P : X 3 → Jet 3}
    {K : X 3 → Fin 3 → Jet 3} {x : X 3} {n : ℕ}

theorem Comparable.restrict (hc : Comparable Ω Λ g) (hs : V ≤ Ω) : Comparable V Λ g :=
  ⟨hc.lower,hc.continuous.mono hs,fun y hy => hc.symmetric y (hs hy),
    fun y hy => hc.bounds y (hs hy)⟩

theorem Equations.restrict (he : Equations Ω g P K) (hs : V ≤ Ω) : Equations V g P K :=
  he.filter_mono (ae_mono (Measure.restrict_mono_set _ hs))

namespace Difference

/-- Identify the jets of the global representatives by uniqueness on
the intersection with the given domain. -/
theorem LocalRegular.data (hr : LocalRegular (n+2) g x) (hx : x ∈ Ω) (w : OrderedJets Ω g P K) :
    ∃ V : Region₃, V ≤ Ω ∧ x ∈ V ∧ Nonempty (LocalData n V g P K) := by
  obtain ⟨W,u,hxW,hu,he⟩ := hr
  let V := W ⊓ Ω
  have hs : V ≤ Ω := inf_le_right
  have hs' : V ≤ W := inf_le_left
  have hv (i j) : u i j =ᵐ[Weighted.vol V] (fun y => g y i j) :=
    ae_restrict_of_ae_restrict_of_subset hs' (he i j)
  choose F H hw hF hH using fun i j => (hu i j).jet₂
  have ha (i j) := (hw i j).agree w hs i j (hv i j)
  exact ⟨V,hs,⟨hxW,hx⟩,⟨⟨u,F,H,hw,hu,hF,hH,hv,fun i j => (ha i j).1,fun i j => (ha i j).2⟩⟩⟩

/-- One compact cutoff works for every scalar component and direction. -/
theorem LocalRegular.step (hr : LocalRegular (n+2) g x) (hx : x ∈ Ω)
    (hc : Comparable Ω Λ g) (w : OrderedJets Ω g P K) (he : Equations Ω g P K) :
    LocalRegular (n+1+2) g x := by
  obtain ⟨V,hs,hxV,⟨d⟩⟩ := hr.data hx w
  have hp := zero_lt_one.trans_le hc.lower
  have hi := hc.continuous_inverse.continuousAt (Ω.isOpen.mem_nhds hx)
  have hsmall : ∀ᶠ y in 𝓝 x, ‖(g y)⁻¹ - (g x)⁻¹‖ ≤ (2 * Λ)⁻¹ := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using
      hi.eventually (closedBall_mem_nhds _ (by positivity : 0 < (2 * Λ)⁻¹))
  obtain ⟨U,hU,ho,hxU⟩ := _root_.mem_nhds_iff.mp (hsmall.and (V.isOpen.mem_nhds hxV))
  obtain ⟨η,hη,_,hk,ht,⟨W,hw,hxW,hW⟩,_⟩ :=
    euclidean_cutoff (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hxU)
  have hV : tsupport η ⊆ V := fun y hy => (hU (ht hy)).2
  have hb (y) (hy : y ∈ tsupport η) : ‖(g y)⁻¹ - (g x)⁻¹‖ ≤ (2 * Λ)⁻¹ := (hU (ht hy)).1
  let T : Region₃ := ⟨W ∩ V,hw.inter V.isOpen⟩
  have htV : T ≤ V := inter_subset_right
  refine ⟨T,fun i j y => η y * d.u i j y,⟨hxW (mem_singleton x),hxV⟩,
    d.gain (hc.restrict hs) (he.restrict hs) hη hk hV hxV hb,fun i j => ?_⟩
  filter_upwards [ae_restrict_mem T.isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset htV (d.value_eq i j)] with y hy hy'
  rw [hW y hy.1,one_mul,hy']

end Difference
open Difference

theorem WeakHarmonicRicciFlat.local_regular (hw : WeakHarmonicRicciFlat Ω Λ g)
    (hx : x ∈ Ω) (n : ℕ) : LocalRegular (n+2) g x := by
  obtain ⟨hc,P,K,w,he⟩ := hw
  induction n with
  | zero => exact local_two w hx
  | succ n ih => exact ih.step hx hc w he

/-- The given matrix field is smooth, its harmonic gauge vanishes, and
both the coordinate and bilinear Ricci tensors vanish everywhere. -/
theorem WeakHarmonicRicciFlat.smooth (hw : WeakHarmonicRicciFlat Ω Λ g) :
    ContDiffOn ℝ ∞ g Ω ∧
    ∀ x ∈ Ω, (∀ j, gauge g j x = 0) ∧ ricci g x = 0 ∧ Chart.ricci (field g) x = 0 := by
  obtain ⟨hs,he⟩ := smooth_of_local hw (fun _ hx => hw.local_regular hx)
  exact ⟨hs, fun x hx => ⟨(he x hx).1,(he x hx).2,
    geometric_ricci_zero hw.1 hs hx (he x hx).2⟩⟩

end Curvature.RicciCoordinates
