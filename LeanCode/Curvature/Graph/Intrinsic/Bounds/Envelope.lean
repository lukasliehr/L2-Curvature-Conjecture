import Curvature.Graph.Intrinsic.Bounds.Basic
import Curvature.Graph.Envelopes

/-!
# A single envelope for all slots through a fixed order

For `st:a15-induced:persistence`, use the unweighted case of
the graph estimates. The working domain is a subdomain of the
enlarged patch with the same label weight. The first envelope
is included separately.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Intrinsic
open Sobolev (axis)
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open Strip (metric matrix path maximum)
open Labels (patch working extended)
local notation "I" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {ι : Type*} {B : ℕ → ℝ} {P : Input L ι Λ M B} {Z : Plan L Λ M}
    (O : Output Z P) (α : ι) (i : Strip.Index Z)

open Envelopes (H H_nonneg H_continuous H_le H_patch orders Hcost Lcost)

def envelope (j : ℕ) := H O α i (j+1) + maximum O α i 1

def envelopeCost (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :=
  Hcost Z B 0 (j+1) + Lcost Z B 0 1

def envelopeDepth (j : ℕ) :=
  max (Envelopes.Hdepth 0 (j+1)) (Envelopes.Ldepth 0 1)

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem envelopeCost_finite (Z : Plan L Λ M) (B : ℕ → ℝ) (j : ℕ) :
    envelopeCost Z B j < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨Envelopes.Hcost_finite ..,Envelopes.Lcost_finite ..⟩

omit [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y] in
theorem envelopeCost_congr (Z : Plan L Λ M) {B B' : ℕ → ℝ} (j : ℕ)
    (h : ∀ a, 3 ≤ a → a ≤ envelopeDepth j → B a = B' a) :
    envelopeCost Z B j = envelopeCost Z B' j :=
  congrArg₂ (· + ·) (Envelopes.Hcost_congr Z 0 (j+1)
    (fun _ hl hu => h _ hl (hu.trans (le_max_left _ _))))
    (Envelopes.Lcost_congr Z 0 le_rfl (fun _ hl hu => h _ hl (hu.trans (le_max_right _ _))))

theorem envelope_continuous (j : ℕ) : Continuous (envelope O α i j) :=
  (H_continuous O α i _).add (Strip.maximum_continuous O α i 1)

theorem envelope_nonneg (j : ℕ) (x : X) : 0 ≤ envelope O α i j x :=
  add_nonneg (H_nonneg O α i _ _) (Strip.maximum_nonneg O α i 1 x)

theorem envelope_ge (j : ℕ) {a : ℕ} (h₁ : 0 < a) (h₂ : a ≤ 2+j) (x : X) :
    maximum O α i a x ≤ envelope O α i j x := by
  by_cases h : a = 1
  · subst a
    exact le_add_of_nonneg_left (H_nonneg O α i (j+1) x)
  have ha : a ∈ orders (j+1) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hh := Finset.single_le_sum (f := fun a => maximum O α i a x)
    (s := orders (j+1)) (fun k _ => Strip.maximum_nonneg O α i k x) ha
  exact (hh.trans (le_add_of_nonneg_left (sq_nonneg _))).trans
    (le_add_of_nonneg_right (Strip.maximum_nonneg O α i 1 x))

theorem envelope_bound (j : ℕ) :
    eLpNorm (envelope O α i j) 2 (patch Z.selection i).μ ≤ envelopeCost Z B j := by
  have hβ : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  refine (eLpNorm_add_le ((H_continuous O α i (j+1)).aestronglyMeasurable)
    ((Strip.maximum_continuous O α i 1).aestronglyMeasurable) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
      (add_le_add ?_ ?_)
  · have hh := H_patch O α i hβ (j+1)
    have he : (patch Z.selection i).weighted 0 (H O α i (j+1)) = H O α i (j+1) := by
      funext x
      simp [Spaces.Patch.weighted]
    rw [Spaces.Patch.size,he] at hh
    exact le_self_add.trans hh
  · have hh := Envelopes.L_bound O α i hβ (le_refl 1)
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (Labels.working_sub Z.selection i))).trans
      (le_self_add.trans (le_self_add.trans (le_self_add.trans hh)))

end Curvature.Graph.Intrinsic
