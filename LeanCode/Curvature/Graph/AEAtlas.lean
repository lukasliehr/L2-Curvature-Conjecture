import Curvature.Graph.AEAtlas.Data
import Curvature.Graph.AEAtlas.Geometry
import Curvature.Weighted.Elliptic.Potential

/-!
# A common one-ended partition atlas for the graph equation

Part 6, `st:fd030-3:ae-atlas`. Select the atlas from the restricted
wave layout and the four scalar bounds. The choice of charts and
the potential bound precede the family index. The proof works for
any permitted restriction of the original layout.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X)
open WaveAtlas (Layout Input Enlargement)
open Weighted.Elliptic (JacobiData)
open Weighted.Elliptic.JacobiData (potential)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [NoncompactSpace Y]
    {r R H Λ M B₂ B₃ : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ}

def auxiliary (E : Layout Y r H N₁) : Geometry E := Classical.choice (geometry E)

def fixed (E : Layout Y r H N₁) (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃) :
    JacobiData Y := (auxiliary E).data hΛ hM h₂ h₃

theorem end_eq (E : Layout Y r H N₁) (hΛ : 1 ≤ Λ) (hM : 0 ≤ M) (h₂ : 0 ≤ B₂)
    (h₃ : 0 ≤ B₃) :
    (fixed E hΛ hM h₂ h₃).endChart = E.Φ ∧ (fixed E hΛ hM h₂ h₃).core.R₀ = H :=
  ⟨(auxiliary E).restricted_end hΛ hM h₂ h₃,(auxiliary E).radius⟩

theorem member (P : Input L A Λ M B) (h : Enlargement L E) (α : A) :
    (fixed E P.lower P.size (P.higher 2) (P.higher 3)).Member (P.metric α) (P.k α) :=
  (auxiliary E).member P h α

variable [MeasurableSpace Y] [BorelSpace Y]

def potentialBound (D : JacobiData Y) : ℝ := D.uniform_potential.choose

/-- All members have the same atlas and the stated common caps. -/
theorem common (P : Input L A Λ M B) (h : Enlargement L E) :
    let D := fixed E P.lower P.size (P.higher 2) (P.higher 3)
    D.endChart = E.Φ ∧ D.core.R₀ = H ∧ 1 ≤ potentialBound D ∧
    ∀ α : A, ∃ d : D.Member (P.metric α) (P.k α),
      d.atlas.Mixed (potential (P.metric α) (P.k α)) ∧
      d.atlas.Λ = D.Λ ∧ d.atlas.Qg ≤ ENNReal.ofReal D.B ∧
      d.atlas.Gc ≤ ENNReal.ofReal D.L₁ ∧ d.atlas.Bg ≤ ENNReal.ofReal (2*D.L₁) ∧
      (∀ p, 0 ≤ potential (P.metric α) (P.k α) p ∧
        potential (P.metric α) (P.k α) p ≤ D.Λ^2 * D.K₀^2) ∧
      d.atlas.centralYNorm (potential (P.metric α) (P.k α)) ≤ ENNReal.ofReal (potentialBound D) := by
  intro D
  obtain ⟨he,hr⟩ := end_eq E P.lower P.size (P.higher 2) (P.higher 3)
  obtain ⟨hp,hp'⟩ := D.uniform_potential.choose_spec
  refine ⟨he,hr,hp,fun α => ?_⟩
  have d : D.Member (P.metric α) (P.k α) := member P h α
  obtain ⟨hm,hq,hb,hv,hy⟩ := hp' d
  exact ⟨d,hm,rfl,hq,d.Gc_bound,hb,hv,hy⟩

end Curvature.Graph.AEAtlas
