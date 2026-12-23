import Curvature.Terminal.Interpolation
import Curvature.Terminal.UnitSystem.Columns

/-!
# Products of the first-order array on a ball

Step 2 of `st:terminal-all:elliptic-step`. The interpolation applies to
the entries of `g-e` from order two and to those of `k` from order one,
both with the amplitude `η` and the scale `R`. Every factor of the first
order array is a derivative of such an entry. A finite list of products
of degree `q+2`, `q ≤ m`, with at least two factors costs a multiple of
`η R^{2m-1}`. A derivative of order `m` of a column costs `η R^{2m-2}`.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Terminal.UnitSystem

open Harmonic (X)
open Harmonic.ExteriorChart (product)
open Harmonic.ExteriorChart.Orders (Terms Valid cost cost_nonneg)
open Calculus.ProductDerivative (Index Field Word Component Factor Data ordered)
open Interpolation (Input Derivative constant constant_ge derivatives products)
open RicciCoordinates (part part_coord)
open Weighted (vol)

/-- The inputs of the interpolation at order `m` on the ball of radius `ρ`. -/
structure Inputs (m : ℕ) (η R ρ : ℝ) (A K : Field) : Prop where
  metric : ∀ i, Input m η R ρ 2 (fun x => difference A x i)
  second : ∀ i, Input m η R ρ 1 (fun x => matrix K x i)

/-- Derivatives along a word depend on the values in an open set. -/
theorem ordered_congr {O : Set X} (hO : IsOpen O) {f g : X → ℝ} (h : EqOn f g O) (I : Word) :
    EqOn (ordered I f) (ordered I g) O := by
  induction I with
  | nil => exact h
  | cons i I ih =>
    intro x hx
    have he : ordered I f =ᶠ[𝓝 x] ordered I g :=
      (hO.eventually_mem hx).mono fun _ hy => ih hy
    change part i (ordered I f) x = part i (ordered I g) x
    rw [part,part,he.fderiv_eq]

variable {m : ℕ} {η R ρ : ℝ} {A K : Field} {O : Set X}

/-- A factor is a derivative of the interpolated entries. -/
theorem Inputs.factor (h : Inputs m η R ρ A K) (hD : Data O A K) (a : Factor) :
    ∃ v, Derivative m η R ρ a.word.length v ∧ EqOn (a.value A K) v O := by
  obtain ⟨c,I⟩ := a
  cases c with
  | metric i p q =>
    refine ⟨ordered (I++[i]) fun x => difference A x (p,q),
      ⟨2,_,h.metric (p,q),I++[i],by simp [Nat.add_comm],rfl⟩,?_⟩
    have he : EqOn (fun x => part i A x p q) (part i fun x => difference A x (p,q)) O := by
      intro x hx
      have hd : DifferentiableAt ℝ A x :=
        (hD.metric.contDiffAt (hD.openSet.mem_nhds hx)).differentiableAt (by simp)
      change part i A x p q = fderiv ℝ (fun y => A y p q - (1 : Block) p q) x _
      rw [fderiv_sub_const]
      exact (part_coord hd i p q).symm
    have ha : ordered (I++[i]) (fun x => difference A x (p,q)) =
        ordered I (part i fun x => difference A x (p,q)) := by
      rw [ordered,List.map_append,directional_append]
      rfl
    rw [ha]
    exact ordered_congr hD.openSet he I
  | second p q =>
    exact ⟨_,⟨1,_,h.second (p,q),I,by simp,rfl⟩,fun _ _ => rfl⟩

theorem product_fin (A K : Field) (l : List Factor) (x : X) :
    product A K l x = ∏ i : Fin l.length, (l.get i).value A K x := by
  rw [product]
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,List.prod_ofFn]
  rfl

theorem degree_fin (l : List Factor) :
    (l.map Factor.degree).sum = ∑ i : Fin l.length, ((l.get i).word.length + 1) := by
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,List.sum_ofFn]
  rfl

theorem product_continuous (hD : Data O A K) (l : List Factor) :
    ContinuousOn (product A K l) O := by
  induction l with
  | nil => exact continuousOn_const (c := (1:ℝ))
  | cons a l ih =>
    refine ((hD.factor_smooth a).continuousOn.mul ih).congr fun x _ => ?_
    rfl

theorem cost_continuous (hD : Data O A K) (L : Terms) : ContinuousOn (cost L A K) O := by
  induction L with
  | nil => exact continuousOn_const (c := (0:ℝ))
  | cons l L ih =>
    refine ((product_continuous hD l).abs.add ih).congr fun x _ => ?_
    simp [cost]

section

variable (h : Inputs m η R ρ A K) (hD : Data O A K) (hO : ball (0:X) ρ ⊆ O)
    (hη : 0 ≤ η) (h₁ : η ≤ 1) (hR : 1 ≤ R) (hρ : 1 ≤ ρ)
include h hD hO hη h₁ hR hρ

/-- One product with at least two factors. -/
theorem product_bound {q : ℕ} (hq : q ≤ m) {l : List Factor}
    (hl : (l.map Factor.degree).sum = q+2 ∧ 2 ≤ l.length) :
    eLpNorm (product A K l) 2 (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * (η * R ^ (2*m-1))) := by
  choose v hv he using fun i : Fin l.length => h.factor hD (l.get i)
  have hs : ∑ i, ((l.get i).word.length + 1) = q+2 := (degree_fin l).symm.trans hl.1
  have hc : product A K l =ᵐ[vol (Weighted.ball ρ)] fun x => ∏ i, v i x := by
    filter_upwards [ae_restrict_mem (Weighted.ball ρ).isOpen.measurableSet] with x hx
    rw [product_fin]
    exact Finset.prod_congr rfl fun i _ => he i (hO ((ball_eq ρ).le hx))
  rw [eLpNorm_congr_ae hc]
  refine (products hη hR hρ hq hl.2 hv hs).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  have hC := zero_le_one.trans (constant_ge m)
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity) hη) hC
  · exact pow_le_of_le_one hη h₁ (by omega)
  · exact pow_le_pow_right₀ hR (by omega)

/-- A finite list of products. -/
theorem cost_bound {q : ℕ} (hq : q ≤ m) {L : Terms} (hL : Valid (q+2) L) :
    eLpNorm (cost L A K) 2 (vol (Weighted.ball ρ)) ≤
      L.length * ENNReal.ofReal (constant m * (η * R ^ (2*m-1))) := by
  induction L with
  | nil =>
    refine (le_of_eq ?_).trans zero_le
    exact eLpNorm_zero' (ε := ℝ) (α := X) (p := 2)
  | cons l L ih =>
    have hm (f : X → ℝ) (hf : ContinuousOn f O) :
        AEStronglyMeasurable f (vol (Weighted.ball ρ)) :=
      (hf.mono ((ball_eq ρ).le.trans hO)).aestronglyMeasurable
        (Weighted.ball ρ).isOpen.measurableSet
    have he : cost (l::L) A K = (fun x => ‖product A K l x‖) + cost L A K := by
      funext x
      simp [cost]
    rw [he]
    refine (eLpNorm_add_le (hm _ (product_continuous hD l)).norm (hm _ (cost_continuous hD L))
      (by norm_num)).trans ?_
    rw [eLpNorm_norm,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add (ih fun k hk => hL k (List.mem_cons_of_mem _ hk))
      (product_bound h hD hO hη h₁ hR hρ hq (hL l List.mem_cons_self))

omit h₁ in
/-- The derivatives of order `m` of the columns. -/
theorem column_low (c : Column) (b : Spatial) {I : Word} (hI : I.length = m) :
    eLpNorm (ordered I ((column c b).value A K)) 2 (vol (Weighted.ball ρ)) ≤
      ENNReal.ofReal (constant m * (η * R ^ (2*m-2))) := by
  obtain ⟨v,hv,he⟩ := h.factor hD ⟨column c b,I⟩
  have hc : ordered I ((column c b).value A K) =ᵐ[vol (Weighted.ball ρ)] v := by
    filter_upwards [ae_restrict_mem (Weighted.ball ρ).isOpen.measurableSet] with x hx
    exact he (hO ((ball_eq ρ).le hx))
  rw [eLpNorm_congr_ae hc]
  have hb := (derivatives hη hR hρ hv).1 (by change I.length ≤ m+1; omega)
  have hn : 2*(I.length-1) = 2*m-2 := by omega
  change _ ≤ ENNReal.ofReal (constant m * (η * R ^ (2*(I.length-1)))) at hb
  rwa [hn] at hb

end

end Curvature.Terminal.UnitSystem
