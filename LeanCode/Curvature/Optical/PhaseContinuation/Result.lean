import Curvature.Optical.PhaseLevels
import Curvature.Optical.RayVariation.Charts

/-!
# Initialization and continuation of the two signed phases

Theorem `st:optical-b:normal-window:continuation`. The ray families of both signs exist on the
whole slab. For (a) the Lipschitz bound of the ray differential in time gives the lower bound
`1/2` on `[0,min(L/2,1/(2D))]`. For (b) the comparison on the open prefix gives the lower bound
`d/2` on the longer interval. In both cases the chart lemma reconstructs the phase and the level
lemma gives the null geometry. All constants are functions of the numerical bounds (and of `C_Φ`
in (b)), so they are chosen before the datum.
-/

open Filter Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical

open NormalData (Sign Family Ψ slice)

namespace NormalBounds
variable (B : NormalBounds)

/-- The time `T₀ = min(L/2,1/(2D))` of part (a). -/
def startTime : ℝ := min (B.L/2) (1/(2*B.D))

theorem startTime_mem : B.startTime ∈ Ioo 0 B.L := by
  have hD := B.D_pos
  exact ⟨lt_min (half_pos B.time_pos) (by positivity),
    (min_le_left _ _).trans_lt (half_lt_self B.time_pos)⟩

/-- The increment `δ = min((L-t_*)/2,c_*)` of part (b) with `c_* = d/(2D)`. -/
def extensionStep (C r : ℝ) : ℝ := min ((B.L-r)/2) (B.increment C)

theorem extensionStep_pos {C r : ℝ} (hC : 1 ≤ C) (hr : r < B.L) : 0 < B.extensionStep C r :=
  lt_min (half_pos (sub_pos.mpr hr)) (B.increment_pos hC)

theorem extensionStep_lt {C r : ℝ} (hr : r < B.L) : r + B.extensionStep C r < B.L := by
  have h : B.extensionStep C r ≤ (B.L-r)/2 := min_le_left _ _
  linarith

end NormalBounds

namespace NormalData
open Angular (Sphere Space)

variable {B : NormalBounds} {D : NormalData B}

/-- The properties of the two constructed phases on `[0,τ]`: both solve the signed equation with
the prescribed initial value, every chart is a diffeomorphism onto `E_ω` with the common comparison
constant `C`, and every level is a smooth embedded null hypersurface transverse to the time slices
with product boundary at the caps. The chart of the slab, the nonzero gradient and the uniqueness
among all phases with the same initial value are included. -/
structure SignedCharts (D : NormalData B) (τ C : ℝ) (u : Sign → Family) : Prop where
  phase : ∀ σ, D.Phase σ (Icc 0 τ) (u σ)
  diffeomorphic : ∀ σ, Diffeomorphic (Icc 0 τ) (u σ)
  comparison : ∀ σ, D.Comparison (Icc 0 τ) (u σ) C
  levels : ∀ σ w s, D.NullLevel (Icc 0 τ) (u σ) w s
  slab : ∀ σ w, ∃ Θ : ℝ × PhaseSpace w → Space,
    SliceDiffeo (Icc 0 τ) (fun p : Event => Ψ (u σ) p.1 w p.2) Θ
  gradient : ∀ σ, ∀ t ∈ Icc 0 τ, ∀ x w, Dx (slice (u σ) t) w x ≠ 0
  unique : ∀ σ (J : Set ℝ) (v : Family), D.Phase σ J v →
    ∀ t ∈ Icc 0 τ ∩ J, ∀ x w, u σ (t,x,w) = v (t,x,w)

/-- A lower bound of the ray differentials of both signs gives both phases with their charts. -/
theorem SignedCharts.of_lower {τ l : ℝ} (hτ : 0 < τ) (hL : τ ≤ B.L) (hl : 0 < l) (R : ∀ σ, D.Rays σ)
    (h : ∀ σ, (R σ).Lower τ l) : ∃ u : Sign → Family, D.SignedCharts τ (B.chartConstant l) u := by
  choose u hu using fun σ => phase_charts (R σ) hτ hL hl (h σ)
  exact ⟨u,{
    phase := fun σ => (hu σ).1
    diffeomorphic := fun σ => (hu σ).2.1
    comparison := fun σ => (hu σ).2.2.1
    levels := fun σ w s => ((hu σ).1.phase_levels (hu σ).2.2.2.1 w s).1
    slab := fun σ => (hu σ).2.2.2.1
    gradient := fun σ => (hu σ).2.2.2.2.1
    unique := fun σ J v hv t ht x w => Phase.unique (hu := (hu σ).1) (ht := ht.1) hv ht.2 x w }⟩

/-- For short times the ray differential is at distance at most `1/2` from the identity. -/
theorem Rays.start_lower {σ : Sign} (R : D.Rays σ) : R.Lower B.startTime (1/2) := by
  intro t ht y w v
  have hD := B.D_pos
  have hs := B.startTime_mem
  have hd : B.D * t ≤ 1/2 := by
    have h₁ : t ≤ 1/(2*B.D) := ht.2.trans (min_le_right _ _)
    calc B.D * t ≤ B.D * (1/(2*B.D)) := mul_le_mul_of_nonneg_left h₁ hD.le
      _ = 1/2 := by field_simp
  have hJ : ‖R.J t y w - R.J 0 y w‖ ≤ 1/2 := by
    refine (R.J_lipschitz (⟨ht.1,ht.2.trans hs.2.le⟩ : t ∈ Icc 0 B.L) y w
      (⟨le_rfl,B.time_pos.le⟩ : (0:ℝ) ∈ Icc 0 B.L)).trans ?_
    rwa [sub_zero,abs_of_nonneg ht.1]
  rw [R.J_zero] at hJ
  have h₂ : ‖R.J t y w v - v‖ ≤ 1/2 * ‖v‖ := by
    have := (R.J t y w - ContinuousLinearMap.id ℝ Space).le_of_opNorm_le hJ v
    simpa using this
  have h₃ : ‖v‖ ≤ ‖R.J t y w v‖ + ‖R.J t y w v - v‖ := by
    have := norm_sub_le (R.J t y w v) (R.J t y w v - v)
    simpa using this
  linarith

/-- Theorem `st:optical-b:normal-window:continuation`. (a) Both phases exist on a common interval
`[0,T₀]` with a common comparison constant. (b) If both phases exist on `[0,t_*)` with comparison
constant `C_Φ`, then they extend by `δ = min((L-t_*)/2,c_*) > 0` with a comparison constant `C'`.
The constants are chosen before the datum and before `t_*`. The levels and the uniqueness are part
of `SignedCharts`. -/
theorem signed_continuation (B : NormalBounds) :
    (∃ T₀ ∈ Ioo 0 B.L, ∃ C : ℝ, 1 ≤ C ∧ ∀ D : NormalData B,
      ∃ u : Sign → Family, D.SignedCharts T₀ C u) ∧
    ∀ Cφ : ℝ, 1 ≤ Cφ → ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 1 ≤ C' ∧ ∀ D : NormalData B,
      ∀ r ∈ Ioo 0 B.L, 0 < min ((B.L-r)/2) c ∧ ∀ u : Sign → Family,
        (∀ σ, D.Phase σ (Ico 0 r) (u σ) ∧ D.Comparison (Ico 0 r) (u σ) Cφ) →
        ∃ v : Sign → Family, D.SignedCharts (r + min ((B.L-r)/2) c) C' v ∧
          ∀ σ, ∀ t ∈ Ico 0 r, ∀ x w, v σ (t,x,w) = u σ (t,x,w) := by
  refine ⟨⟨B.startTime,B.startTime_mem,_,B.one_le_chartConstant (1/2),fun D => ?_⟩,
    fun Cφ hC => ⟨B.increment Cφ,B.increment_pos hC,_,
      B.one_le_chartConstant (B.lowerRate Cφ / 2),fun D r hr => ?_⟩⟩
  · exact SignedCharts.of_lower B.startTime_mem.1 B.startTime_mem.2.le one_half_pos
      (fun σ => (D.ray_existence σ).some) fun σ => Rays.start_lower _
  · have hp : 0 < B.extensionStep Cφ r := B.extensionStep_pos hC hr.2
    have hb : r + B.extensionStep Cφ r ≤ B.L := (B.extensionStep_lt hr.2).le
    refine ⟨hp,fun u hu => ?_⟩
    obtain ⟨v,hv⟩ := SignedCharts.of_lower (add_pos hr.1 hp) hb (half_pos (B.lowerRate_pos hC))
      (fun σ => (D.ray_existence σ).some) fun σ =>
        (hu σ).1.prefix_variation hr.1 (hu σ).2 _ ⟨hp.le,min_le_right _ _⟩ hb
    refine ⟨v,hv,fun σ t ht x w => hv.unique σ _ _ (hu σ).1 t ⟨⟨ht.1,?_⟩,ht⟩ x w⟩
    exact ht.2.le.trans (le_add_of_nonneg_right hp.le)

end NormalData

end Curvature.Optical
