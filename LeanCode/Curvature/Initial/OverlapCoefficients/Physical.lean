import Curvature.Initial.Cap
import Curvature.Graph.JetBound.Flow

/-!
# Fréchet jets of the physical fields on the shell

The input overlap estimate uses multi-indices. Recover the full
differentials by reading one coordinate at a time, keeping the
same weight for all coordinate directions.
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Real Topology ENNReal
noncomputable section

namespace Curvature.Initial.OverlapCoefficients
open Curvature.Graph (JetBound)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Mat)
open Sobolev (directional axis sum_coord_axis)
open Extension.Classical (Choices Setup)
open Annulus (CutoffInput Parameters)

set_option synthInstance.maxSize 1536
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem constant_jet {x : ι → E} {f : ι → V} {w : ι → ℝ} (n : ℕ) (hw : ∀ i, 0 ≤ w i)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C * w i) :
    JetBound n x w (fun i _ => f i) := by
  refine ⟨fun _ => contDiffAt_const,hw,fun k _ => ⟨C,hc,fun i => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · rw [norm_iteratedFDeriv_zero]
    exact h i
  rw [iteratedFDeriv_const_of_ne hk.ne',Pi.zero_apply,norm_zero]
  exact mul_nonneg hc (hw i)

theorem reindex {n : ℕ} {x : ι → E} {f : ι → E → V} {w : ι → ℝ}
    (h : JetBound n x w f) {κ : Type*} (a : κ → ι) :
    JetBound n (fun j => x (a j)) (fun j => w (a j)) (fun j => f (a j)) := by
  refine ⟨fun j => h.smooth (a j),fun j => h.nonneg (a j),fun k hk => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.estimate k hk
  exact ⟨C,hC,fun j => hb (a j)⟩

private theorem directional_last {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (l : List A) (a : A) (f : A → B) :
    directional (l ++ [a]) f = directional l (fun y => fderiv ℝ f y a) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.cons_append,directional,ih]
    rfl

theorem of_coordinates {x : ι → Ambient} {w : ι → ℝ} {f : ι → Ambient → V} {n : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (h : ∀ l : List (Fin 3), l.length ≤ n → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ‖directional (l.map axis) (f i) (x i)‖ ≤ C * w i) :
    JetBound n x w f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C,hC,hb⟩ := h [] le_rfl
    exact JetBound.of_zero (fun i => (hs i).contDiffAt) hw hC hb
  | succ n ih =>
    obtain ⟨C,hC,hb⟩ := h [] (Nat.zero_le _)
    refine (JetBound.of_zero (fun i => (hs i).contDiffAt) hw hC hb).succ ?_
    have hp (j : Fin 3) : JetBound n x w (fun i y => fderiv ℝ (f i) y (axis j)) := by
      refine ih (fun i => ((hs i).fderiv_right (by simp)).clm_apply contDiff_const) ?_
      intro l hl
      obtain ⟨D,hD,ha⟩ := h (l ++ [j]) (by simp [hl])
      simpa only [List.map_append,List.map_singleton,directional_last] using
        (show ∃ D' : ℝ, 0 ≤ D' ∧ ∀ i, ‖directional ((l ++ [j]).map axis) (f i) (x i)‖ ≤
          D' * w i from ⟨D,hD,ha⟩)
    let L (j : Fin 3) := ContinuousLinearMap.smulRightL ℝ Ambient V
      (EuclideanSpace.proj (𝕜 := ℝ) j)
    have ht (j) := (hp j).post (L j)
    refine (((ht 0).add (ht 1)).add (ht 2)).congr fun i => .of_forall fun y => ?_
    apply ContinuousLinearMap.ext
    intro v
    conv_rhs => rw [← sum_coord_axis v,map_sum]
    rw [Fin.sum_univ_three,map_smul,map_smul,map_smul]
    rfl

variable {c : Choices} {S : Setup c} {p : Parameters S}

theorem physical {x : ι → Ambient} (D : ι → CutoffInput p) (f : ι → Field)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hx : ∀ i, x i ∈ Cap.overlap)
    (hn : ∀ i m, Annulus.cNorm Cap.overlap m (f i) ≤ Cap.shellNorm (D i).g (D i).k m)
    (n : ℕ) :
    JetBound n x (fun i => (D i).d.η.toReal) f := by
  refine of_coordinates (fun _ => ENNReal.toReal_nonneg) hf fun l hl => ?_
  have hC := Cap.constant_pos p n
  refine ⟨√(n.factorial:ℝ) * Cap.constant p n,by positivity,fun i => ?_⟩
  have hh := (Cap.ordered_bound (hf i) (hx i) hl).trans (mul_le_mul_right
    ((hn i n).trans (le_add_self.trans ((Cap.estimates (D i)).overlap_bound n))) _)
  rw [← ofReal_norm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity),← mul_assoc] at hh
  have he := (Cap.entry_le (f i) (x i) l.get).trans hh
  rw [Weighted.directions,List.ofFn_get] at he
  exact he

end Curvature.Initial.OverlapCoefficients
