import Curvature.Optical.Massive.Slice.Absorb
import Curvature.Optical.Massive.Slice.Morrey
import Curvature.Optical.Massive.Slice.Supply

/-!
# From a local estimate to the uniform slice bounds

For each centre, use the same local constants and the threshold
chosen before the slice. The countable cover is used only after
the curvature term is absorbed. The final estimate for the actual
gradient comes from the original, unlocalized equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.Massive.Slice

open Sharp (X Cutoff)
open Sobolev (Hs Gradient HasWeakGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply L1Loc Test schwartz)
open Initial.PlanarMultipliers
open Initial.ForcedStrip.Norms (Horizontal Represents testProduct testProduct_apply)
open Initial.ForcedStrip.Measurable (testMap)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

open Sobolev (L2Class)
open Graph (Models Shifted)
open Graph (physical_as physical_ae)

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [FiniteDimensional ℂ W]
    {C₀ h η C : ℝ} {D : Block W} {P : Small C₀ h η} {d : ℂ}
    {F : Hs 1 2 W} {G : L2Class 2 (Gradient 2 W)} {r : Hs (-(1/2)) 2 (Gradient 2 W)}
    {B M : ℝ} {a : X}

def smallCost (C₀ B : ℝ) (D : Block W) :=
  threshold (Morrey.cost C₀ B D) (curvatureCost C₀ D)

def supCost (C₀ C B : ℝ) (D : Block W) :=
  topCost (Morrey.cost C₀ B D) (curvatureCost C₀ D) (sourceCost C B) B

omit [CompleteSpace W] in
theorem supCost_nonneg (h₀ : 1 ≤ C₀) (hC : 1 ≤ C) (hB : 1 ≤ B) (D : Block W) :
    0 ≤ supCost C₀ C B D :=
  topCost_nonneg (Morrey.cost_one h₀ (zero_le_one.trans hB) D)
    (curvatureCost_nonneg h₀ D) (sourceCost_nonneg hC hB) hB

theorem Data.top (H : Data D P C d F G r M) (hD : D.Clifford) (N : Models D.extra P C)
    (hd : d = Complex.I ∨ d = -Complex.I) (χ : Cutoff) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hK : ∀ a : X, Nonempty (Localization.Cutoff a B))
    (hs : η ≤ smallCost C₀ B D) :
    MemLp (Hs.physical zero_le_one F) ⊤ volume ∧
      lpNorm (Hs.physical zero_le_one F) ⊤ volume ≤ supCost C₀ C B D * M := by
  have ht : eLpNorm (Hs.physical zero_le_one F) ⊤ volume ≤ ENNReal.ofReal (supCost C₀ C B D * M) := by
    refine Localization.Cutoff.global (B := B) fun a => ?_
    obtain ⟨K⟩ := hK a
    obtain ⟨u,v,hu,hn,hv,he⟩ := H.localized hD N hd χ K hB
    obtain ⟨g,_,ht,_,hb⟩ := Morrey.local_estimate H.weak K.smooth K.compact K.bound
      K.derivative hu hv
    have hh := absorb (Morrey.cost_one P.bounds.one (zero_le_one.trans hB) D)
      (curvatureCost_nonneg P.bounds.one D) hB P.bounds.size.2 hs
      lpNorm_nonneg (norm_nonneg u) H.first hn (he ht)
      ((le_add_of_nonneg_right lpNorm_nonneg).trans hb)
    refine ⟨K,?_⟩
    rw [← eLpNorm_congr_ae hu,← ofReal_lpNorm ht]
    exact ENNReal.ofReal_le_ofReal hh
  refine ⟨⟨(Lp.memLp _).1,ht.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  rw [← toReal_eLpNorm (Lp.memLp _).1]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (supCost_nonneg P.bounds.one hC hB D) H.nonneg) ht

def fullCost (C₀ C B : ℝ) (D : Block W) :=
  totalCost (Morrey.cost C₀ 0 D) (curvatureCost C₀ D) C (supCost C₀ C B D)

theorem Data.full (H : Data D P C d F G r M) (hD : D.Clifford) (N : Models D.extra P C)
    (hd : d = Complex.I ∨ d = -Complex.I) (χ : Cutoff) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hK : ∀ a : X, Nonempty (Localization.Cutoff a B))
    (hs : η ≤ smallCost C₀ B D) :
    ∃ (v : Hs (1/2) 2 (Gradient 2 W)) (g : L2Class 2 (Gradient 2 W)),
      Hs.physical half.1.le v = G ∧ HasWeakGradient ⊤ (Hs.physical zero_le_one F) g ∧
      MemLp (Hs.physical zero_le_one F) ⊤ volume ∧
      MemLp (Hs.physical zero_le_one F) 4 volume ∧ MemLp g 4 volume ∧
      lpNorm (Hs.physical zero_le_one F) ⊤ volume +
        lpNorm (Hs.physical zero_le_one F) 4 volume + lpNorm g 4 volume + ‖v‖ ≤
        fullCost C₀ C B D * M := by
  obtain ⟨ht,hx⟩ := H.top hD N hd χ hC hB hK hs
  obtain ⟨v,hv,hn⟩ := estimate N hD.extra hd χ
    ((Lp.memLp G).ae_eq (list_ae G).symm) H.equation ht
  have he := hv.trans (list_ae G)
  obtain ⟨g,hg,h₁,h₂,hy⟩ := Morrey.global_estimate H.weak ht he
  refine ⟨v,g,Lp.ext he,hg,ht,h₁,h₂,?_⟩
  rw [add_assoc (lpNorm _ ⊤ volume)]
  exact finish (Morrey.cost_one P.bounds.one le_rfl D)
    (curvatureCost_nonneg P.bounds.one D) P.bounds.size.2
    lpNorm_nonneg (norm_nonneg F) H.first hx
    (hn.trans (mul_le_mul_of_nonneg_left (add_le_add_left H.source _) (by norm_num))) hy

theorem chart_bounds (χ : Cutoff) (h₀ : 1 ≤ C₀) (hD : D.Clifford) (hC : 1 ≤ C) :
    Bounds C₀ C D := by
  obtain ⟨B,hB,hK⟩ := Localization.Cutoff.exists_uniform
  have hs : 0 < smallCost C₀ B D :=
    threshold_pos (Morrey.cost_one h₀ (zero_le_one.trans hB) D) (curvatureCost_nonneg h₀ D)
  refine ⟨_,fullCost C₀ C B D,hs,?_⟩
  intro h η P he N N' d S hd f
  exact (data N hD hC S f).full hD N' hd χ hC hB hK he

end Curvature.Optical.Massive.Slice
