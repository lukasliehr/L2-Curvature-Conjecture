import Curvature.Graph.Shifted.Bounds
import Curvature.Graph.Shifted.Hilbert
import Curvature.Graph.Shifted.Margin
import Curvature.Weighted.Elliptic.MixedInverse
import Curvature.Graph.AEAtlas

/-!
# One shifted weight for the entire family

Lemma 28.18. Choose the weight, the inverse bound and the lapse
margin from the auxiliary data before introducing a metric or
a second form. The equivalence uses the mixed Banach spaces with
their original sum norms on both sides.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic
open Harmonic (metricMatrix volumeMeasure)
open Harmonic.Buffered (symbols)
local notation "I" => 𝓘(ℝ,X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

variable [MeasurableSpace M] [BorelSpace M]

set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def AtlasData.Shifted (A : AtlasData hg) (V : M → ℝ) (δ C c : ℝ) : Prop :=
  CompleteSpace (A.XSpace δ) ∧ CompleteSpace (A.Y δ) ∧
  ∃ L : A.XSpace δ ≃L[ℝ] A.Y δ,
    (∀ x, A.yRepr δ (L x) =ᵐ[A.μ] operator hg V (A.reprX x)) ∧
    (∀ y, ‖L.symm y‖ ≤ C * ‖y‖) ∧
    ∃ z : A.Y δ, A.yRepr δ z =ᵐ[A.μ] V ∧
      ∃! v : M → ℝ, Continuous v ∧ v =ᵐ[A.μ] A.reprX (L.symm z) ∧ ∀ p, c ≤ 1 - v p

namespace JacobiData
variable (D : JacobiData M) (P : ℝ)

def exponent := shiftEpsilon (D.hilbertBudget P) D.correctionBudget

theorem exponent_mem : D.exponent P ∈ Ioc (0:ℝ) (1/4) :=
  shiftEpsilon_mem (D.hilbertBudget_one P) D.correctionBudget_one

theorem index_mem : -1/2 + D.exponent P ∈ Ico (-1/2:ℝ) 0 :=
  shiftIndex_mem (D.hilbertBudget_one P) D.correctionBudget_one

def shiftBound :=
  let H := D.core.shiftCost (D.hilbertBudget P) D.correctionBudget
  let G := (D.core.graphCost D.Λ (ENNReal.ofReal (2*D.L₁)) (ENNReal.ofReal P)
    (D.index_mem P)).toReal
  max 1 ((1+G)*H+G)

theorem shiftBound_one : 1 ≤ D.shiftBound P := le_max_left _ _

namespace Member
variable {D P} {k : BilinearField I M} (h : D.Member hg k)

set_option maxHeartbeats 2200000 in
theorem shifted_operator (hP : 1 ≤ P)
    (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) :
    let δ := shiftIndex (D.hilbertBudget P) D.correctionBudget
    ∃ L : h.atlas.XSpace δ ≃L[ℝ] h.atlas.Y δ,
      (∀ x, h.atlas.yRepr δ (L x) =ᵐ[h.atlas.μ] operator hg (potential hg k) (h.atlas.reprX x)) ∧
      ∀ y, ‖L.symm y‖ ≤ D.shiftBound P * ‖y‖ := by
  intro δ
  obtain ⟨L,hl,hk⟩ := h.atlas.shifted_hilbert h.mixed.potential
    (D.hilbertBudget_one P) D.correctionBudget_one (h.central_partition hP hB) h.correction_small
  have hw : eLpNorm (potential hg k) 4 h.atlas.μ ≤ ENNReal.ofReal P := le_add_self.trans hB
  obtain ⟨T,ht,hb⟩ := h.atlas.mixed_inverse h.mixed (D.index_mem P) h.Bg_bound hw
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top L hl
    (D.core.shiftCost_one (D.hilbertBudget P) D.correctionBudget) hk
  exact ⟨T,ht,fun y => (hb y).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))⟩

theorem shifted (hP : 1 ≤ P) (hB : h.atlas.centralYNorm (potential hg k) ≤ ENNReal.ofReal P) :
    h.atlas.Shifted (potential hg k) (-1/2 + D.exponent P) (D.shiftBound P) (D.margin P) := by
  obtain ⟨L,hl,hk⟩ := h.shifted_operator hP hB
  obtain ⟨T,ht,_,he,_⟩ := h.mixed_lapse hP hB
  exact ⟨inferInstance,h.atlas.y_complete _,L,hl,hk,h.atlas.shift_lapse (D.index_mem P).1
    T L ht hl h.mixed.potential h.potentialClass_ae
    (h.atlas.lapse_smooth h.mixed.potential) he (h.lower hP hB)⟩

end Member

theorem common_shift : ∃ ε C c : ℝ, ε ∈ Ioc (0:ℝ) (1/4) ∧ 1 ≤ C ∧ c ∈ Ioc (0:ℝ) 1 ∧
    ∀ {g : BilinearField I M} {hg : IsRiemannian I g} {k : BilinearField I M}
      (h : D.Member hg k), h.atlas.Shifted (potential hg k) (-1/2+ε) C c := by
  obtain ⟨P,hP,hb⟩ := D.uniform_potential
  exact ⟨D.exponent P,D.shiftBound P,D.margin P,D.exponent_mem P,D.shiftBound_one P,
    ⟨D.margin_pos P,D.margin_le_one hP⟩,fun h => h.shifted hP (hb h).2.2.2.2⟩

end JacobiData
end Curvature.Weighted.Elliptic

namespace Curvature.Graph.AEAtlas
open Harmonic (X)
open WaveAtlas (Layout Input Enlargement)
open Weighted.Elliptic.JacobiData (potential)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [NoncompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {r R H Λ M : ℝ} {N N₁ : ℕ} {L : Layout Y r R N} {E : Layout Y r H N₁}
    {A : Type*} {B : ℕ → ℝ}

theorem shifted_inverse (P : Input L A Λ M B) (h : Enlargement L E) :
    ∃ ε C c : ℝ, ε ∈ Ioc (0:ℝ) (1/4) ∧ 1 ≤ C ∧ c ∈ Ioc (0:ℝ) 1 ∧
      ∀ α, (member P h α).atlas.Shifted (potential (P.metric α) (P.k α)) (-1/2+ε) C c := by
  obtain ⟨ε,C,c,he,hC,hc,hs⟩ := (fixed E P.lower P.size (P.higher 2) (P.higher 3)).common_shift
  exact ⟨ε,C,c,he,hC,hc,fun α => hs (member P h α)⟩

end Curvature.Graph.AEAtlas
