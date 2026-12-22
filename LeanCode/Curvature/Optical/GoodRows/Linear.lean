import Curvature.Optical.GoodRows.Estimate
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Good curvature rows as linear functions of the five null components

For `st:first-optical:fixed-k:weyl`, the estimate is on all Weyl
tensors, with the original ordered square sums. Factor the three
rows simultaneously through the image of the five components.
-/

open Module
open scoped Real
noncomputable section

namespace Curvature.Optical.GoodRows

open Bel (IsWeyl value entries entries_apply leftDual)
open Bel.Null (Index outgoing incoming axis alpha beta betaBar rho sigma squareSq vectorSq)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V}
    (hb : Observer.LorentzFrame L.toLinearMap b 0)

private theorem smul_weyl {U : Components} (h : WeylArray.IsWeyl U) (t : ℝ) :
    WeylArray.IsWeyl (t • U) where
  toPairSkew := h.toPairSkew.smul _
  exchange i j k l := by simp only [Pi.smul_apply,h.exchange i j k l]
  cyclic i j k l := by simp only [Pi.smul_apply,← smul_add,h.cyclic,smul_zero]
  trace j l := by
    change (∑ i, WeylArray.sign i * (t * U i j i l)) = 0
    simp only [mul_left_comm _ t,← Finset.mul_sum]
    exact (congrArg (t * ·) (h.trace j l)).trans (mul_zero _)

include hb in
def weyl : Submodule ℝ (Tensor V 0 4) where
  carrier := {F | IsWeyl L F}
  zero_mem' := by
    change IsWeyl L 0
    rw [Bel.isWeyl_iff hb,Bel.entries_zero]
    constructor
    · constructor
      · constructor <;> intros <;> simp
      · intros; rfl
    · intros; simp
    · intros; simp [WeylArray.ricci]
  add_mem' {F G} hF hG := by
    change IsWeyl L (F+G)
    rw [Bel.isWeyl_iff hb,Bel.entries_add]
    exact ((Bel.isWeyl_iff hb).mp hF).add ((Bel.isWeyl_iff hb).mp hG)
  smul_mem' t F hF := by
    change IsWeyl L (t • F)
    rw [Bel.isWeyl_iff hb,Bel.entries_smul]
    exact smul_weyl ((Bel.isWeyl_iff hb).mp hF) t

include hb in
theorem sigma_eq {F : Tensor V 0 4} (h : IsWeyl L F) :
    sigma b F L b.orientation = value F (axis b 0) (axis b 1) (b 0) (b 3) := by
  rw [sigma,Bel.Null.rho_eq b (h.dual hb rfl).toPairSkew]
  change entries b (leftDual L b.orientation F) 0 3 0 3 = _
  rw [entries_apply,screen_dual h hb]

abbrev Data := Bel.Null.Square × Bel.Null.Vector × ℝ × ℝ × Bel.Null.Vector

def channels : weyl hb →ₗ[ℝ] Data where
  toFun F := (alpha b F.val,beta b F.val,rho b F.val,
    value F.val (axis b 0) (axis b 1) (b 0) (b 3),betaBar b F.val)
  map_add' F G := by
    ext <;> simp [alpha,beta,rho,betaBar,value,mul_add]
  map_smul' t F := by
    ext <;> simp [alpha,beta,rho,betaBar,value,mul_left_comm _ t]

theorem channels_apply (F : weyl hb) :
    channels hb F = (alpha b F.val,beta b F.val,rho b F.val,
      sigma b F.val L b.orientation,betaBar b F.val) := by
  rw [sigma_eq hb F.property]
  rfl

variable (i : Index) (Z Y : V)

def rows : weyl hb →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun F := (value F.val (axis b i) (outgoing b) Z Y,
    value F.val (axis b 0) (axis b 1) Z Y,value F.val (outgoing b) (incoming b) Z Y)
  map_add' _ _ := by simp [value]
  map_smul' _ _ := by simp [value]

private theorem triple_zero {a b c : ℝ} (h : |a| + |b| + |c| ≤ 0) : (a,b,c) = (0,0,0) := by
  have hab := (le_add_of_nonneg_right (abs_nonneg c)).trans h
  have ha := (le_add_of_nonneg_right (abs_nonneg b)).trans hab
  have hb := (le_add_of_nonneg_left (abs_nonneg a)).trans hab
  have hc := (le_add_of_nonneg_left (add_nonneg (abs_nonneg a) (abs_nonneg b))).trans h
  rw [abs_nonpos_iff.mp ha,abs_nonpos_iff.mp hb,abs_nonpos_iff.mp hc]

theorem ker_le : LinearMap.ker (channels hb) ≤ LinearMap.ker (rows hb i Z Y) := by
  intro F hF
  have he := LinearMap.mem_ker.mp hF
  rw [channels_apply] at he
  change (_,_,_,_,_) = (0,0,0,0,0) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨ha,hv,hr,hs,hw⟩ := he
  have hm : magnitude b L F.val = 0 := by
    simp [magnitude,ha,hv,hr,hs,hw,squareSq,vectorSq]
  have h := bound (F := F.val) F.property hb i Z Y
  rw [hm,mul_zero,zero_mul,zero_mul] at h
  exact LinearMap.mem_ker.mpr (triple_zero h)

end Curvature.Optical.GoodRows
