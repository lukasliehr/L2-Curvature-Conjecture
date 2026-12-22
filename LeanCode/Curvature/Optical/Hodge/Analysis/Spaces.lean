import Curvature.Optical.Hodge.Analysis.Graph

/-!
# Leaf spaces and cap norms

Definition 76.1 (`st:hodge:setting`), parts (5)–(7). Compact
smooth lists give a dense set in the area pivot. The fractional
space uses the quadratic interpolation functional for the injective
first projection. Finiteness of a cap size includes area L²
membership of the fixed-plane trace.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Setting
open Sharp (X time slab)
open Sobolev (L2Class)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Setting s E M) (ht : t ∈ Icc 0 s)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}

theorem include₁_dense (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) :
    DenseRange (H.include₁ ht 𝕜 r) := by
  letI := H.area_finite ht
  have hd : Dense {w : H.H0 t 𝕜 r | ∃ u : X → Components 𝕜 r,
      ⇑w =ᵐ[H.area t] u ∧ HasCompactSupport u ∧ ContDiff ℝ ∞ u} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  refine hd.mono ?_
  rintro w ⟨u,hw,hk,hu⟩
  have hg : MemLp (H.grad ht u) 2 (H.area t) :=
    (H.grad_smooth ht hu).continuous.memLp_of_hasCompactSupport (H.grad_compact ht hk)
  have hc : WithLp.toLp 2 (w,hg.toLp _) ∈ H.core ht 𝕜 r := ⟨u,hu,hk,hw,hg.coeFn_toLp⟩
  exact ⟨⟨_,subset_closure hc⟩,rfl⟩

def H1 (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) : Submodule 𝕜 (H.H0 t 𝕜 r) :=
  (H.include₁ ht 𝕜 r).toLinearMap.range

theorem mem_H1 (u : H.H0 t 𝕜 r) :
    u ∈ H.H1 ht 𝕜 r ↔ ∃! v : H.graph ht 𝕜 r, H.include₁ ht 𝕜 r v = u := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,rfl,fun _ h => H.include₁_injective ht 𝕜 r h⟩
  rintro ⟨v,hv,_⟩
  exact ⟨v,hv⟩

def Hs (𝕜 : Type*) [RCLike 𝕜] (r : ℕ) (a : ℝ) : Submodule 𝕜 (H.H0 t 𝕜 r) :=
  (H.pair₁ ht 𝕜 r).finite a

theorem mem_Hs (a : ℝ) (u : H.H0 t 𝕜 r) :
    u ∈ H.Hs ht 𝕜 r a ↔ H.HsSize ht a u < ⊤ := by
  rw [Hs,Interpolation.Pair.mem_finite]
  exact and_iff_right (Interpolation.Pair.mem_inclusion (H.include₁_injective ht 𝕜 r) u)

include H in
theorem initial : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl,H.time.1.le⟩

open scoped Classical in
def capSize (u : L2Class 2 (Components 𝕜 r)) : ℝ≥0∞ :=
  if h : MemLp u 2 (H.area 0) then H.HsSize H.initial (1/2) (h.toLp _) else ⊤

theorem capSize_finite (u : L2Class 2 (Components 𝕜 r)) :
    H.capSize u < ⊤ ↔ ∃ w : H.H0 0 𝕜 r, ⇑w =ᵐ[H.area 0] u ∧ w ∈ H.Hs H.initial 𝕜 r (1/2) := by
  constructor
  · intro hu
    unfold capSize at hu
    split at hu
    · rename_i h
      exact ⟨h.toLp _,h.coeFn_toLp,(H.mem_Hs H.initial _ _).mpr hu⟩
    exact (lt_irrefl _ hu).elim
  rintro ⟨w,hw,hm⟩
  have hg := (Lp.memLp w).ae_eq hw
  have he : hg.toLp _ = w := Lp.ext (hg.coeFn_toLp.trans hw.symm)
  rw [capSize,dif_pos hg,he]
  exact (H.mem_Hs H.initial _ _).mp hm

end Curvature.Optical.Hodge.Setting
