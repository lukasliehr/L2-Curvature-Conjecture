import Curvature.Optical.Hodge.Analysis.Spaces
import Curvature.Optical.Hodge.Analysis.Weak
import Curvature.Sharp.Setting.Mixed

/-!
# Mixed norms and first-order energy of a weak section

Definition 76.1 (`st:hodge:setting`), parts (5)–(7). Bulk norms
use the unweighted product and fixed leaves use area. The cap
contribution tests the actual continuous component trace in the
initial area pivot and then in its order-one-half space. All sizes
are extended values.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge
open Sharp (X time slab openSlab)
open Sobolev (L2Class HasWeakDeriv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (H : Setting s E M) {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

local notation "V" => Components 𝕜 r
local notation "W" => Gradient 𝕜 r
local notation "D" => ℝ × X

namespace Setting

/-- Literal supremum over included leaves, with the area measure on every leaf. -/
def leafSup (p : ℝ≥0∞) (u : D → V) :=
  ⨆ t ∈ Icc 0 s, eLpNorm (fun x => u (t,x)) p (H.area t)

def leafLp (p : ℝ≥0∞) (u : D → V) (t : ℝ) :=
  eLpNorm (fun x => u (t,x)) p (H.area t)

theorem leafSup_bound (p : ℝ≥0∞) (u : D → V) {t : ℝ} (ht : t ∈ Icc 0 s) :
    H.leafLp p u t ≤ H.leafSup p u := le_iSup₂_of_le t ht le_rfl

/-- The order on the mixed norm is the outer y exponent followed by the inner t exponent. -/
def mixed (s : ℝ) (p q : ℝ≥0∞) (u : D → V) : ℝ≥0∞ := Sharp.xt s p q u

def Q (s : ℝ) (u : D → V) : ℝ≥0∞ := Sharp.Q s u

theorem Q_eq (s : ℝ) (u : D → V) :
    Q s u = essSup (fun x => eLpNorm (fun t => u (t,x)) 2 (time s)) volume := by
  rw [Q, Sharp.Q, Sharp.xt, eLpNorm_exponent_top, eLpNormEssSup]
  simp only [enorm_eq_self]

/-- Components of both weak derivatives, without any initial Sobolev requirement. -/
structure EnergyData (u : D → V) where
  dt : D → V
  dx : D → W
  mem : MemLp u 2 (slab s)
  time_mem : MemLp dt 2 (slab s)
  space_mem : MemLp dx 2 (slab s)
  time_weak : WeakTime s u dt
  space_weak : H.WeakGradient u dx

namespace EnergyData

variable {H} {u u' : ℝ × X → Components 𝕜 r} (F : H.EnergyData u)

theorem derivatives (G : H.EnergyData u') (he : u =ᵐ[slab s] u') :
    F.dt =ᵐ[slab s] G.dt ∧ F.dx =ᵐ[slab s] G.dx := by
  refine ⟨?_,(F.space_weak.congr he EventuallyEq.rfl).unique G.space_weak F.space_mem G.space_mem⟩
  rw [Sharp.slab_open] at he ⊢
  exact (HasWeakDeriv.congr F.time_weak he EventuallyEq.rfl).unique G.time_weak

def bulk : ℝ≥0∞ :=
  eLpNorm u 2 (slab s) + eLpNorm F.dx 2 (slab s) + eLpNorm F.dt 2 (slab s)

theorem bulk_finite : F.bulk < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨F.mem.2,F.space_mem.2⟩,F.time_mem.2⟩

def value : ℝ → L2Class 2 V :=
  (F.time_weak.timeValue H.time.1 F.mem F.time_mem).choose

theorem timeValue : TimeValue s u F.value :=
  (F.time_weak.timeValue H.time.1 F.mem F.time_mem).choose_spec

theorem cap_classical (hu : ContinuousOn u (Icc 0 s ×ˢ univ)) :
    ⇑(F.value 0) =ᵐ[H.area 0] fun y => u (0,y) :=
  (H.area_ae H.initial).mpr (F.timeValue.classical H.time.1 hu H.initial)

def size : ℝ≥0∞ := F.bulk + H.capSize (F.value 0)

theorem finite_iff : F.size < ⊤ ↔
    ∃ w : H.H0 0 𝕜 r, ⇑w =ᵐ[H.area 0] F.value 0 ∧ w ∈ H.Hs H.initial 𝕜 r (1/2) := by
  rw [size, ENNReal.add_lt_top, and_iff_right F.bulk_finite, H.capSize_finite]

theorem congr (G : H.EnergyData u') (he : u =ᵐ[slab s] u') :
    F.bulk = G.bulk ∧ F.size = G.size := by
  obtain ⟨ht,hx⟩ := F.derivatives G he
  have hb : F.bulk = G.bulk := by
    rw [bulk,bulk,eLpNorm_congr_ae he,eLpNorm_congr_ae hx,eLpNorm_congr_ae ht]
  have hc := (F.timeValue.congr he).unique G.timeValue H.time.1 H.initial
  exact ⟨hb,by rw [size,size,hb,hc]⟩

end EnergyData

open scoped Classical in
def E1 (u : D → V) : ℝ≥0∞ :=
  if h : Nonempty (H.EnergyData u) then (Classical.choice h).bulk else ⊤

open scoped Classical in
def energy (u : D → V) : ℝ≥0∞ :=
  if h : Nonempty (H.EnergyData u) then (Classical.choice h).size else ⊤

theorem sizes {u : D → V} (F : H.EnergyData u) :
    H.E1 u = F.bulk ∧ H.energy u = F.size := by
  have h : Nonempty (H.EnergyData u) := ⟨F⟩
  rw [E1, energy, dif_pos h, dif_pos h]
  exact (Classical.choice h).congr F EventuallyEq.rfl

theorem E1_finite {u : D → V} : H.E1 u < ⊤ ↔ Nonempty (H.EnergyData u) := by
  constructor
  · intro h
    by_contra hn
    rw [E1,dif_neg hn] at h
    exact lt_irrefl _ h
  rintro ⟨F⟩
  exact (H.sizes F).1.trans_lt F.bulk_finite

theorem energy_finite {u : D → V} : H.energy u < ⊤ ↔
    ∃ F : H.EnergyData u, ∃ w : H.H0 0 𝕜 r,
      ⇑w =ᵐ[H.area 0] F.value 0 ∧ w ∈ H.Hs H.initial 𝕜 r (1/2) := by
  constructor
  · intro h
    unfold energy at h
    split at h
    · rename_i hF
      exact ⟨Classical.choice hF,(Classical.choice hF).finite_iff.mp h⟩
    exact (lt_irrefl _ h).elim
  rintro ⟨F,hw⟩
  exact (H.sizes F).2.trans_lt (F.finite_iff.mpr hw)

end Setting
end Curvature.Optical.Hodge
