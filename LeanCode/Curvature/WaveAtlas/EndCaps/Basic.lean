import Curvature.WaveAtlas.Atlas.Layout
import Curvature.Green.EndCores
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Compact caps and connected exteriors

For `st:fb203-1:end-caps`, the compactness argument uses the inner
label cover up to radius R+3r. Beyond this cover use compact annuli
in the end. Connectedness is obtained from the continuous radial map
on the product of a ray and the unit sphere.
-/

open Filter MeasureTheory Metric Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
open Weighted (exterior)
open Green (endCap endTail closedTail)

def annulus (a b : ℝ) : Set X := {x | ‖x‖ ∈ Icc a b}

theorem annulus_compact (a b : ℝ) : IsCompact (annulus a b) := by
  refine (isCompact_closedBall (0:X) b).of_isClosed_subset
    (isClosed_Icc.preimage continuous_norm) ?_
  exact fun x hx => mem_closedBall_zero_iff.mpr hx.2

theorem exterior_connected {H : ℝ} (hh : 0 ≤ H) : IsConnected (exterior H : Set X) := by
  have hs : IsConnected (sphere (0:X) 1) := isConnected_sphere
    (one_lt_rank_of_one_lt_finrank (by simp [X] : 1 < finrank ℝ X)) _ zero_le_one
  have he : (exterior H : Set X) =
      (fun z : ℝ × X => z.1 • z.2) '' (Ioi H ×ˢ sphere (0:X) 1) := by
    ext x
    constructor
    · intro hx
      have hp := hh.trans_lt (show H < ‖x‖ from hx)
      refine ⟨(‖x‖,‖x‖⁻¹ • x),⟨hx,mem_sphere_zero_iff_norm.mpr ?_⟩,
        smul_inv_smul₀ hp.ne' _⟩
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
      change H < ‖t • x‖
      rw [norm_smul,Real.norm_of_nonneg (hh.trans (le_of_lt ht)),
        mem_sphere_zero_iff_norm.mp hx,mul_one]
      exact ht
  rw [he]
  exact ((isConnected_Ioi).prod hs).image _ (continuous_fst.smul continuous_snd).continuousOn

namespace Layout

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R H s : ℝ} {N : ℕ} (L : Layout Y r R N)

theorem end_norm {x : Y} (hx : x ∈ L.Φ.source) : R < ‖L.Φ x‖ :=
  L.end_target.le (L.Φ.map_source hx)

theorem cap_mono : Monotone (endCap L.Φ) :=
  fun _ _ h _ hx hy => hx ⟨hy.1,h.trans_lt hy.2⟩

theorem cap_cover : endCap L.Φ (R+3*r) ⊆
    ⋃ i, (L.φ i).source ∩ L.φ i ⁻¹' ball (0:X) r := by
  intro x hx
  apply L.cover
  by_cases hk : x ∈ L.K
  · exact .inl hk
  have hs : x ∈ L.Φ.source := by rw [L.end_source]; exact hk
  exact .inr ⟨hs,L.end_norm hs,(Green.cap_mem hs).mp hx⟩

omit [ChartedSpace X Y] in
theorem compact_ball {c : OpenPartialHomeomorph Y X} {p : X} {a : ℝ}
    (hs : closedBall p a ⊆ c.target) :
    IsCompact (c.source ∩ c ⁻¹' closedBall p a) := by
  rw [← c.symm_image_eq_source_inter_preimage hs]
  exact (isCompact_closedBall p a).image_of_continuousOn (c.continuousOn_symm.mono hs)

theorem compact_annulus (hs : R < s) (H : ℝ) : IsCompact (L.Φ.symm '' annulus s H) := by
  have he : annulus s H ⊆ L.Φ.target := by rw [L.end_target]; exact fun _ hx => hs.trans_le hx.1
  exact (annulus_compact s H).image_of_continuousOn (L.Φ.continuousOn_symm.mono he)

theorem compact_cap (H : ℝ) : IsCompact (endCap L.Φ H) := by
  have hr := L.r_mem.1
  have h (i : Fin N) : IsCompact ((L.φ i).source ∩ L.φ i ⁻¹' closedBall (0:X) r) :=
    compact_ball (by rw [L.core_target]; exact closedBall_subset_ball (by linarith))
  refine ((isCompact_iUnion h).union (L.compact_annulus (show R < R+3*r by linarith) H)).of_isClosed_subset
    (Green.endTail_open L.Φ H).isClosed_compl ?_
  intro x hx
  by_cases hs : x ∈ endCap L.Φ (R+3*r)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp (L.cap_cover hs)
    exact .inl (mem_iUnion.mpr ⟨i,hi.1,ball_subset_closedBall hi.2⟩)
  have he : x ∈ endTail L.Φ (R+3*r) := not_not.mp hs
  exact .inr ⟨L.Φ x,⟨le_of_lt he.2,(Green.cap_mem he.1).mp hx⟩,L.Φ.left_inv he.1⟩

theorem tail_connected (hh : R < H) : IsConnected (endTail L.Φ H) := by
  have he := (Green.end_images L.end_target hh).1
  rw [endCap,compl_inj_iff] at he
  rw [he]
  refine (exterior_connected (zero_le_one.trans (L.R_ge.trans hh.le))).image _
    (L.Φ.continuousOn_symm.mono ?_)
  rw [L.end_target]
  exact fun _ hx => hh.trans hx

end Layout
end Curvature.WaveAtlas
