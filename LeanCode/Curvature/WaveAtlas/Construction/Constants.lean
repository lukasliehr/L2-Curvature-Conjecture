import Curvature.Einstein.Filled
import Curvature.WaveAtlas.Cut
import Curvature.WaveAtlas.Local.Basic
import Curvature.WaveAtlas.JetBounds.Embedding

/-!
# Uniform choices for a fixed geometry

Step 1 of Theorem 132.29 (`st:a15-collar:wave`). The fixed cutoff
family, the weighted budget and the second filled cap determine the
wave width, first-jet bound and all subsequent time margins. No
higher budget or family is supplied to these choices.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.WaveAtlas.Construction

open Harmonic (X)
open Einstein.Filled (Packet Data required)
open Einstein.ConstraintFields (Field)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {r R Λ M : ℝ} {N : ℕ} {L : Layout Y r R N}

structure Constants (L : Layout Y r R N) (Λ M : ℝ) where
  lower : 1 ≤ Λ
  size : 0 ≤ M
  aW : ℝ
  K : ℝ
  high : ℕ → ℝ → ℝ → ℝ
  positive : 0 < aW
  short : 2*aW ≤ 1
  bound : 0 < K
  solve : ∀ B : ℕ → ℝ, B 2 = L.cutoffs.fillOrder M 0 2 →
    ∀ h k, Data Λ (L.cutoffs.fillSize M) B h k →
    ∃ G, Packet lower aW (K * Einstein.Filled.N h k)
      (fun i j => high i j (B (required i j))) h k G

namespace Constants

theorem exists_constants (L : Layout Y r R N) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) :
    Nonempty (Constants L Λ M) := by
  obtain ⟨a,K,S,ha,hs,hk,h⟩ := Einstein.Filled.packet_constants hΛ
    (L.cutoffs.fillSize_nonneg M) (L.cutoffs.fillOrder_nonneg M 0 2)
  exact ⟨⟨hΛ,hm,a,K,S,ha,hs,hk,h⟩⟩

def choose (L : Layout Y r R N) (hΛ : 1 ≤ Λ) (hm : 0 ≤ M) : Constants L Λ M :=
  (exists_constants L hΛ hm).some

variable (c : Constants L Λ M)

def cW := Einstein.Filled.cW c.lower

def T := min (min 1 (c.aW/4)) (min (r/(32*c.cW)) (r/(32*Flow.c Λ)))

def S := 1 + c.K * (L.cutoffs.fillSize M + L.cutoffs.fillOrder M 0 2)

def J := 1 + max 0 (JetBounds.factor * c.high 1 2 (L.cutoffs.fillOrder M 0 2))

def a := Local.width r Λ c.T c.J / 4

def jet (B : ℕ → ℝ) (i : ℕ) :=
  JetBounds.factor * c.high i 2 (L.cutoffs.fillOrder M B (required i 2))

theorem jet_order {i : ℕ} (hi : 1 ≤ i) : required i 2 = i+1 := by
  unfold required
  norm_num
  omega

theorem jet_congr {B B' : ℕ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (he : ∀ j, 3 ≤ j → j ≤ i+1 → B j = B' j) : c.jet B i = c.jet B' i := by
  unfold jet
  rw [jet_order hi,L.cutoffs.fillOrder_congr M B (i+1) he]

theorem J_ge : 1 ≤ c.J := le_add_of_nonneg_right (le_max_left _ _)

theorem J_bound (B : ℕ → ℝ) : c.jet B 1 ≤ c.J := by
  rw [jet,jet_order (le_refl 1),L.cutoffs.fillOrder_low M B (by decide : 1+1 ≤ 2)]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)

theorem S_ge : 1 ≤ c.S :=
  le_add_of_nonneg_right (mul_nonneg c.bound.le
    (add_nonneg (L.cutoffs.fillSize_nonneg M) (L.cutoffs.fillOrder_nonneg M 0 2)))

theorem cW_pos : 0 < c.cW := Einstein.Filled.cW_pos c.lower

theorem speed_pos (hΛ : 1 ≤ Λ) : 0 < Flow.c Λ :=
  sq_pos_of_pos (by linarith)

theorem T_mem : c.T ∈ Ioc (0:ℝ) 1 := by
  have hr := L.r_mem.1
  have h₁ := c.positive
  have h₂ := c.cW_pos
  have h₃ := speed_pos c.lower
  refine ⟨?_,(min_le_left _ _).trans (min_le_left _ _)⟩
  unfold T
  positivity

theorem T_lt : 2*c.T < c.aW := by
  have h : c.T ≤ c.aW/4 := (min_le_left _ _).trans (min_le_right _ _)
  linarith [c.positive]

theorem T_speed : Flow.c Λ*c.T ≤ r/32 := by
  have h : c.T ≤ r/(32*Flow.c Λ) := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [(le_div_iff₀ (mul_pos (by norm_num) (speed_pos c.lower))).mp h]

theorem T_wave : c.cW * (2*c.T) < r/8 := by
  have h : c.T ≤ r/(32*c.cW) := (min_le_right _ _).trans (min_le_left _ _)
  linarith only [(le_div_iff₀ (mul_pos (by norm_num) c.cW_pos)).mp h,L.r_mem.1]

theorem width : Local.width r Λ c.T c.J ∈ Ioo (0:ℝ) c.T := by
  have hs := Local.speed_pos c.lower c.T c.J
  have hr := Local.radius_pos L.r_mem.1 c.lower
  exact ⟨lt_min (half_pos c.T_mem.1) (div_pos hr (by positivity)),
    (min_le_left _ _).trans_lt (half_lt_self c.T_mem.1)⟩

theorem a_pos : 0 < c.a := div_pos c.width.1 (by norm_num)

theorem twice_lt : 2*c.a < c.T := by unfold a; linarith [c.width.1,c.width.2]

theorem a_mem : c.a ∈ Ioc (0:ℝ) 1 :=
  ⟨c.a_pos,by linarith [c.a_pos,c.twice_lt,c.T_mem.2]⟩

theorem in_wave {t : ℝ} (ht : t ∈ Ioo (-(2*c.T)) (2*c.T)) :
    t ∈ Icc (-c.aW) c.aW :=
  Ioo_subset_Icc_self (Ioo_subset_Ioo (neg_le_neg c.T_lt.le) c.T_lt.le ht)

end Constants
end Curvature.WaveAtlas.Construction
