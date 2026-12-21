import Curvature.Graph.Coefficients
import Curvature.Graph.Envelopes
import Curvature.Graph.SmoothMap.Rows

/-!
# Majorants for the smooth graph substitution

For Lemma 28.23, take the cost of each order before the input.
The majorant for the time derivative uses the weighted second
power, while the full derivative retains a lone first jet and
uses a weighted sixth power.
-/

open Filter MeasureTheory Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.Coefficients
open scoped Curvature.Graph.SpatialFlow Curvature.Graph.SmoothMap
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000
open WaveAtlas (Layout Input)
open WaveAtlas.Construction (Plan Output)
open CoefficientFormula (leading lower)
open Envelopes (H Hcost Lcost Hcost_finite Lcost_finite)
open SmoothMap (jetDomain)
open Spaces (Patch)
local notation "I" => 𝓘(ℝ,X)
universe u v
variable {Y : Type v} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold I ∞ Y] [T2Space Y] [SecondCountableTopology Y]
    [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}
    {B : ℕ → ℝ} {Z : Plan L Λ M} {β : ℝ}

theorem scale (Q : Patch) (β : ℝ) (p : ℝ≥0∞) {C : ℝ} {c : ℝ≥0∞}
    (hc : 0 ≤ C) (ht : c < ⊤) {f : X → ℝ} (hf : Continuous f)
    (hb : Q.size β p f ≤ c) :
    Q.Mem β p (fun y => C * f y) ∧
      Q.size β p (fun y => C * f y) ≤ ENNReal.ofReal (C * c.toReal) := by
  let g := fun y => C * f y
  have he : Q.weighted β g = C • Q.weighted β f := by
    funext y
    simp only [Patch.weighted,Pi.smul_apply,smul_eq_mul,g,mul_left_comm]
  have hi : Q.size β p g ≤ ENNReal.ofReal (C * c.toReal) := by
    rw [Patch.size,he,ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal ht.ne]
    refine le_trans ?_ (mul_le_mul_right hb _)
    rw [Patch.size,mul_add,← Real.enorm_of_nonneg hc]
    exact add_le_add eLpNorm_const_smul_le (eLpNorm_const_smul_le (c := C) (f := f))
  have hl := ENNReal.add_lt_top.mp (show _ + _ < ⊤ from hi.trans_lt ENNReal.ofReal_lt_top)
  have hm : Continuous g := continuous_const.mul hf
  exact ⟨⟨⟨Envelopes.weighted_measurable Q hm β,hl.1⟩,hm.aestronglyMeasurable,hl.2⟩,hi⟩

def rowCost (Z : Plan L Λ M) (B : ℕ → ℝ) (β : ℝ) (m : ℕ) :=
  max (cost.{u,v} Z B m)
    (cost.{u,v} Z B m * (Hcost Z B β m + Lcost Z B β 1).toReal)

def rowDepth (β : ℝ) (n : ℕ) :=
  max (max 3 (n+2)) (max (Envelopes.Hdepth β n) (Envelopes.Ldepth β 1))

theorem row_congr {B' : ℕ → ℝ} (Z : Plan L Λ M) (β : ℝ) (n : ℕ)
    (he : ∀ j, 3 ≤ j → j ≤ rowDepth β n → B j = B' j) :
    rowCost.{u,v} Z B β n = rowCost.{u,v} Z B' β n := by
  rw [rowCost,rowCost,cost_congr (B := B) (B' := B') Z n
    (fun j hj hj' => he j hj (hj'.trans (le_max_left _ _))),
    Envelopes.Hcost_congr Z β n (B := B) (B' := B')
      (fun j hj hj' => he j hj (hj'.trans ((le_max_left _ _).trans (le_max_right _ _)))),
    Envelopes.Lcost_congr Z β le_rfl (B := B) (B' := B')
      (fun j hj hj' => he j hj (hj'.trans ((le_max_right _ _).trans (le_max_right _ _))))]

def permitted (Z : Plan L Λ M) :=
  jetDomain (Strip.width Z) (FirstJets.slope Z.c.C Z.c.a)

theorem data {A : Type u} {P : Input L A Λ M B} (O : Output Z P)
    (α : A) (i : Strip.Index Z) (hβ : β ∈ Ico (0:ℝ) 1)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry (leading O α i))
      ((Labels.working Z.selection i : Set X) ×ˢ permitted Z))
    (hb : ContDiffOn ℝ ∞ (Function.uncurry (lower O α i))
      ((Labels.working Z.selection i : Set X) ×ˢ permitted Z))
    (hz : ∀ x ∈ Labels.working Z.selection i, lower O α i x 0 = 0) :
    SmoothMap.Coefficients (Labels.patch Z.selection i) β (permitted Z)
      (rowCost.{u,v} Z B β) (leading O α i) (lower O α i) := by
  have ht (z) (h : z ∈ permitted Z) : z.1 ∈ Strip.times Z := abs_le.mp h.1.le
  have hp (z) (h : z ∈ permitted Z) : ‖z.2‖ ≤ FirstJets.slope Z.c.C Z.c.a := h.2.le
  have hc (n) := zero_le_one.trans (cost_one.{u,v} Z B n)
  have hh (n) : Hcost Z B β n + Lcost Z B β 1 < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨Hcost_finite ..,Lcost_finite ..⟩
  refine ⟨fun n => (cost_one.{u,v} Z B n).trans (le_max_left _ _),ha,hb,hz,?_,?_,?_⟩
  · intro n x hx z h
    exact (estimate O α i (Labels.working_sub _ i hx) (ht z h) (hp z h)
      (le_refl n)).1.trans (le_max_left _ _)
  · intro n
    obtain ⟨hm,hk⟩ := scale _ β 2 (hc (n+1)) (hh (n+1)) (Envelopes.H_continuous O α i (n+1))
      ((Envelopes.H_patch O α i hβ (n+1)).trans le_self_add)
    exact ⟨_,hm,hk.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),fun _ hx z h =>
      (estimate O α i (Labels.working_sub _ i hx) (ht z h) (hp z h)
        (Nat.le_succ n)).2.2 le_rfl⟩
  · intro n
    obtain ⟨hm,hk⟩ := scale _ β 6 (hc (n+1)) (hh (n+1))
      ((Envelopes.H_continuous O α i (n+1)).add (Strip.maximum_continuous O α i 1))
      (Envelopes.H_plus_patch O α i hβ (n+1))
    exact ⟨_,hm,hk.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)),fun _ hx z h =>
      (estimate O α i (Labels.working_sub _ i hx) (ht z h) (hp z h) (le_refl (n+1))).2.1⟩

end Curvature.Graph.Coefficients
