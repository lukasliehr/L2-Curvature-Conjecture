import Curvature.Optical.Bootstrap.Sharp.Windows.Face
import Curvature.Optical.Bootstrap.Degenerate

/-!
# Heat-block windows on the degenerate prefixes

For step 4 of `st:a16-sharp:main`, a zero full sum forces every
restriction of the same blocks to vanish. At zero duration the
only time carries the prescribed cap field in its initial frame.
Its area sum is the value on the singleton window.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff)
open Sharp.Frame (Leaf ListSpace)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive.EnergyProduct (restrict)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} {r : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 550000

theorem WindowControl.vanish {g : ℕ → Time s → ℝ≥0∞} {S : ℝ≥0∞}
    (h : WindowControl g S) (hz : S = 0) (I : Window s) :
    windowSum g I = 0 :=
  le_bot_iff.mp ((h.le I).trans_eq hz)

theorem zero_windows {H : Hodge.Setting s Space Space} (L : Hodge.Comparison H)
    {u : PlaneEvent → ListSpace r} (hb : L.B0 p (restrict s u) = 0) :
    WindowControl (areaBlocks p L u) (L.B0 p (restrict s u)) := by
  have ha : L.AllTimes p (restrict s u) := by
    by_contra hn
    rw [Hodge.Comparison.B0,if_neg hn] at hb
    exact ENNReal.top_ne_zero hb
  have he : (∑' j, ⨆ t, areaBlocks p L u j t) = L.B0 p (restrict s u) := by
    rw [Hodge.Comparison.B0,if_pos ha]
    rfl
  refine ⟨fun j => ?_,he,hb.trans_lt ENNReal.zero_lt_top⟩
  have hj : areaBlocks p L u j = 0 := by
    funext t
    exact le_bot_iff.mp ((le_iSup (areaBlocks p L u j) t).trans
      ((ENNReal.le_tsum (f := fun i => ⨆ a, areaBlocks p L u i a) j).trans_eq (he.trans hb)))
  rw [hj]
  exact continuous_const

theorem zero_size_windows (P : Prefix C p K₀ h 0 s) (hs : 0 < s) (σ : Sign)
    (w₀ : Sphere) (z : ℝ) :
    let A := Degenerate.select P hs σ w₀ z
    ∀ L : Hodge.Comparison A.setting,
      WindowControl (areaBlocks p L (A.setting.list A.setting.w))
        (L.B0 p (restrict s (A.setting.list A.setting.w))) ∧
      WindowControl (areaBlocks p L (A.setting.list (scalarField (A.B.mass A.z))))
        (L.B0 p (restrict s (A.setting.list (scalarField (A.B.mass A.z))))) := by
  intro A L
  have hb := (Degenerate.positive P hs σ w₀ z).2.2.2.2.2.2 L
  rw [Degenerate.six,mul_zero,ENNReal.ofReal_zero] at hb
  exact ⟨zero_windows L (le_bot_iff.mp ((le_add_self.trans le_self_add).trans hb)),
    zero_windows L (le_bot_iff.mp (le_add_self.trans hb))⟩

variable {M : ℝ≥0∞}

def capBlocks (p : Profiles) (L : Leaf K₀ M) (F : Field r) (j : ℕ) (_t : Time 0) : ℝ≥0∞ :=
  Blocks.size L (fun v => ‖(L.read (0+r)).symm (Blocks.output p L v j)‖ₑ) F

theorem cap_windows (p : Profiles) (L : Leaf K₀ M) (F : Field r)
    (hb : Blocks.intrinsic p L F < ⊤) :
    WindowControl (capBlocks p L F) (Blocks.intrinsic p L F) := by
  have hm : MemLp (L.list F) 2 L.P.μ := by
    by_contra hn
    rw [Blocks.intrinsic,Blocks.size,dif_neg hn] at hb
    exact lt_irrefl _ hb
  refine ⟨fun _ => continuous_const,?_,hb⟩
  haveI : Nonempty (Time 0) := ⟨⟨0,left_mem_Icc.mpr le_rfl⟩⟩
  simp only [capBlocks,Blocks.intrinsic,Blocks.size,dif_pos hm,iSup_const,Blocks.area]

theorem WindowControl.singleton {g : ℕ → Time 0 → ℝ≥0∞} {S : ℝ≥0∞}
    (h : WindowControl g S) (I : Window 0) : windowSum g I = S := by
  have hz (t : Time 0) : t.val = 0 := le_antisymm t.property.2 t.property.1
  have he : I = full le_rfl := Subtype.ext (Prod.ext (Subtype.ext (hz _)) (Subtype.ext (hz _)))
  rw [he,h.whole]

theorem singleton_windows (P : Prefix C p K₀ h η 0) (σ : Sign) (w₀ : Sphere) (z : ℝ) :
    let B := (P.singleton rfl).branch σ w₀
    let L := Root.leaf (B.P z)
    WindowControl (capBlocks p L (B.cap z).w) (Blocks.intrinsic p L (B.cap z).w) ∧
    WindowControl (capBlocks p L (scalar (B.cap z).mass))
      (Blocks.intrinsic p L (scalar (B.cap z).mass)) := by
  intro B L
  have hb := ((P.singleton rfl).bounds σ w₀ z).cap.area_bound.trans_lt ENNReal.ofReal_lt_top
  exact ⟨cap_windows p L _ (le_self_add.trans_lt hb),cap_windows p L _ (le_add_self.trans_lt hb)⟩

end Curvature.Optical.Bootstrap.SharpEstimate
