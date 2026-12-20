import Curvature.Harmonic.SelectSamples.Labels
import Curvature.Harmonic.SelectSamples.Local

/-!
# Selection of labelled harmonic charts

Lemma 17.40 (`st:fd019-2:select-samples`). For each positive level n+1,
use the final generation of a finite tree with depth ⌈(n+1)/δ⌉.
Taking all earlier levels as well gives nested finite sets. Select the
chart for each label and manifold once, starting at its own threshold.
-/

open Filter Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic

open Selection
local notation "I" => 𝓘(ℝ, X)

universe u

variable {M : ℕ → Type u} [∀ j, TopologicalSpace (M j)] [∀ j, ChartedSpace X (M j)]
    [∀ j, IsManifold I ∞ (M j)] [∀ j, T2Space (M j)] [∀ j, ConnectedSpace (M j)]
    {g : ∀ j, BilinearField I (M j)} {L : ℕ → ℝ} {r₀ ε : ℝ}

/-- The centres and their charts are defined for every label on its whole
tail. No compactness or radius assumptions beyond the given L are used. -/
theorem select_samples (hg : ∀ j, IsRiemannian I (g j)) (p : ∀ j, M j)
    (hr : 0 < r₀) (hε : ε ∈ Ioc (0:ℝ) (1/20)) (_hL : ∀ j, 0 < L j)
    (ht : Tendsto L atTop atTop)
    (hk : ∀ j ρ, 0 < ρ → ρ ≤ L j → IsCompact (closedBall (hg j) (p j) ρ))
    (hh : ∀ j q, q ∈ (hg j).spatialBall (p j) (L j) →
      ENNReal.ofReal r₀ ≤ radius (hg j) ε q) :
    ∃ A : Type, Nonempty (Samples hg p r₀ ε A) := by
  classical
  obtain ⟨P,hP⟩ := finite_cover hr ε
  obtain ⟨k,hm,hk'⟩ := thresholds ht r₀
  let W (n : ℕ) := Fin ⌈((n:ℝ) + 1) / mesh r₀ ε⌉₊ → P
  have nets (n j : ℕ) (h : k n ≤ j) :
      ∃ F : W n → (hg j).spatialBall (p j) (n+1),
        ∀ z ∈ (hg j).spatialBall (p j) (n+1),
          ∃ w, (hg j).edist z (F w) < ENNReal.ofReal (mesh r₀ ε) :=
    finite_net hr hε hP (by positivity) (hk' n j h) (hk j) (hh j)
  choose F hF using nets
  let D := labels W hm
  let point : ∀ a : Index W, ∀ j, D.start a ≤ j →
      (hg j).spatialBall (p j) ((birth W a : ℝ) + 1) := by
    rintro (_ | ⟨n,w⟩) j hj
    · refine ⟨p j,?_⟩
      rw [(hg j).spatialBall_connected]
      change (hg j).dist (p j) (p j) < _
      rw [((hg j).dist_zero_iff _ _).mpr rfl]
      positivity
    · exact F n j ((start W hm _).symm.le.trans hj) w
  have charts (a : Index W) (j : ℕ) (h : D.start a ≤ j) :
      ∃ χ, IsHarmonicChart (hg j) (point a j h) (r₀/2) ε χ ∧
        ball 0 (4 * (r₀/10)) ⊆ χ.target :=
    chart_at hr hε (by positivity) (hk' (birth W a) j ((start W hm a).symm.le.trans h))
      (hk j) (hh j) (point a j h).property
  choose χ hχ hi using charts
  refine ⟨Index W,⟨⟨hr,hε,D,fun a j h => (point a j h).val,χ,hχ,hi,fun _ _ => rfl,?_,?_⟩⟩⟩
  · intro n j h a ha
    have hle : (birth W a : ℝ) + 1 ≤ (n:ℝ) + 1 :=
      add_le_add_left (Nat.cast_le.mpr ((mem_level W).mp ha)) 1
    exact (point a j ((D.start_le ha).trans h)).property.trans_le (ENNReal.ofReal_le_ofReal hle)
  · intro n j h z hz
    obtain ⟨w,hw⟩ := hF n j h z hz
    exact ⟨some ⟨n,w⟩,(mem_level W).mpr le_rfl,hw⟩

end Curvature.Harmonic
