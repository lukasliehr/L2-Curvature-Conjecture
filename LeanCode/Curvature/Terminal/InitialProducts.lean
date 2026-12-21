import Curvature.Terminal.InitialProducts.Pointwise

/-!
# Products in spatial contractions

Lemma 126.3 (`st:initial-all:products`). Choose a Ricci or second-form
jet for the L² input, or two copies of k. Each further factor spends
at most its weight in the intrinsic hierarchy. Metric entries have
weight zero and absolute value at most one in an orthonormal frame.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Terminal.InitialProducts

open Harmonic (X)
open Tensor.WeightedContractions (Factor)
open Sequence (ControlledCover)
open Sequence.InitialHierarchy (L P_product)

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

universe u v
variable (D : MaximalData.{u}) {r S N B : ℝ} {κ : Type v} {p : κ → D.M}
    (h : ControlledCover.{u,0,0,v} D.metric r S N p)
    (hB : 0 ≤ B) (h₀ : D.P 0 ≤ ENNReal.ofReal B)
    {m : ℕ} (hm : 1 ≤ m) (hf : D.P m < ⊤)

local notation "μ" => D.metric.spatialVolume b₀

def cost (m : ℕ) (r S N B : ℝ) :=
  pointConstant r S N B * (1 + L m ^ 2 * B)

def constant (m : ℕ) (r S N B : ℝ) :=
  max 1 ((cost m r S N B)^m * √3)

theorem one_le_constant (m : ℕ) (r S N B : ℝ) : 1 ≤ constant m r S N B :=
  le_max_left _ _

include h hB in
theorem cost_ge (m : ℕ) : 1 ≤ cost m r S N B :=
  one_le_mul_of_one_le_of_one_le (point_ge D h hB)
    (le_add_of_nonneg_right (by positivity))

include hB h₀ hm hf in
theorem step {a b : ℕ} (hab : a+b ≤ m) :
    (1 + D.P a) * D.P b ≤ ENNReal.ofReal (1 + L m ^ 2 * B) * D.P (a+b) := by
  have hn := P_product D hm hf hab
  have hp := ENNReal.toReal_le_of_le_ofReal hB h₀
  have hq := ENNReal.ofReal_le_ofReal (hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) ENNReal.toReal_nonneg))
  have ge {i : ℕ} (hi : i ≤ m) : ENNReal.ofReal (D.P i).toReal = D.P i :=
    ENNReal.ofReal_toReal ((D.P_mono hi).trans_lt hf).ne
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ge (show a ≤ m by omega),
    ge (show b ≤ m by omega),ENNReal.ofReal_mul (by positivity),ge hab] at hq
  rw [ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one,add_mul,add_mul,
    one_mul,one_mul]
  exact add_le_add (D.P_mono (by omega)) hq

include h hB h₀ hm hf in
theorem multiply (l : List Factor) {f : D.M → ℝ} {b : ℕ}
    (hb : weight l + b ≤ m) (hc : Continuous f) {K : ℝ≥0∞}
    (hs : eLpNorm f 2 μ ≤ K * D.P b) :
    eLpNorm (fun x => prod D l x * f x) 2 μ ≤
      ENNReal.ofReal (cost m r S N B) ^ weight l * K * D.P (weight l+b) := by
  induction l with
  | nil => simpa [prod,weight] using hs
  | cons a l ih =>
    have hw : weight (a::l) = a.weight + weight l := rfl
    rw [hw] at hb ⊢
    have hi := ih (by omega)
    by_cases ha : a = .g
    · subst a
      simpa only [Factor.weight,zero_add,prod,List.map_cons,List.prod_cons,
        show ∀ x, magnitude D .g x = 1 from fun _ => if_pos rfl,one_mul] using hi
    have hp : 1 ≤ a.weight := by
      cases a with
      | g => exact (ha rfl).elim
      | k => exact le_rfl
      | R n | J n => simp [Factor.weight]
    let g := fun x => prod D l x * f x
    have hgc : Continuous g := (continuous_prod D l).mul hc
    have hgm := D.metric.spatialVolume_measurable b₀ hgc.measurable
    have hu : eLpNorm (fun x => prod D (a::l) x * f x) 2 μ ≤
        (ENNReal.ofReal (pointConstant r S N B) * (1 + D.P a.weight)) * eLpNorm g 2 μ := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' _ hgm.aestronglyMeasurable
      refine .of_forall fun x => ?_
      change ‖magnitude D a x * prod D l x * f x‖ₑ ≤ _
      rw [mul_assoc,enorm_mul,Real.enorm_of_nonneg (magnitude_nonneg D a x)]
      exact mul_le_mul_left (pointwise D h hB h₀ a x) _
    refine (hu.trans (mul_le_mul_right hi _)).trans ?_
    have he := step D hB h₀ hm hf (a := a.weight) (b := weight l+b) (by omega)
    let X := ENNReal.ofReal (pointConstant r S N B)
    let C := ENNReal.ofReal (cost m r S N B)
    have hC : 1 ≤ C := ENNReal.one_le_ofReal.mpr (cost_ge D h hB m)
    have hpow : C * C ^ weight l ≤ C ^ (a.weight + weight l) := by
      rw [pow_add]
      exact mul_le_mul_left (by simpa using pow_le_pow_right₀ hC hp) _
    calc
      _ = X * ((1 + D.P a.weight) * D.P (weight l+b)) * (C ^ weight l * K) := by
          unfold X C
          ac_rfl
      _ ≤ X * (ENNReal.ofReal (1 + L m ^ 2 * B) * D.P (a.weight+(weight l+b))) *
            (C ^ weight l * K) := mul_le_mul_left (mul_le_mul_right he _) _
      _ = (C * C ^ weight l) * K * D.P (a.weight + weight l + b) := by
          rw [← mul_assoc X,show X * ENNReal.ofReal (1 + L m ^ 2 * B) = C from
            (ENNReal.ofReal_mul (zero_le_one.trans (point_ge D h hB))).symm,
            ← Nat.add_assoc]
          ac_rfl
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left hpow _) _

private theorem k_mem {l : List Factor} (h : ∀ a ∈ l, a.weight < 2)
    (hp : 0 < weight l) : Factor.k ∈ l := by
  by_contra hk
  have hz : (l.map Factor.weight).sum = 0 := by
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    have h₂ := h a ha
    cases a <;> simp_all [Factor.weight]
  exact hp.ne' hz

theorem choose_input (l : List Factor) (hl : 2 ≤ weight l) :
    ∃ (t : List Factor) (f : D.M → ℝ) (b : ℕ),
      weight t + b + 2 = weight l ∧ Continuous f ∧
      eLpNorm f 2 μ ≤ ENNReal.ofReal (√3) * D.P b ∧
      prod D l = fun x => prod D t x * f x := by
  by_cases hh : ∃ a ∈ l, 2 ≤ a.weight
  · obtain ⟨a,ha,hw⟩ := hh
    have he := List.perm_cons_erase ha
    have ht := (he.map Factor.weight).sum_eq
    change weight l = a.weight + weight (l.erase a) at ht
    refine ⟨l.erase a,magnitude D a,a.weight-2,by omega,continuous_magnitude D a,
      (magnitude_two D a hw).trans (le_mul_of_one_le_left zero_le
        (ENNReal.one_le_ofReal.mpr (by norm_num))),?_⟩
    funext x
    exact (he.map (fun b => magnitude D b x)).prod_eq.trans (mul_comm _ _)
  push Not at hh
  have hm := k_mem hh (by omega)
  let t := l.erase Factor.k
  have hp : l.Perm (.k::t) := List.perm_cons_erase hm
  have he : weight l = 1 + weight t := (hp.map Factor.weight).sum_eq
  have hm' := k_mem (l := t) (fun a ha => hh a (List.mem_of_mem_erase ha)) (by omega)
  have he' : l.Perm (.k::.k::t.erase .k) := hp.trans ((List.perm_cons_erase hm').cons _)
  have hw : weight l = 1+(1+weight (t.erase .k)) := (he'.map Factor.weight).sum_eq
  refine ⟨t.erase .k,fun x => magnitude D .k x * magnitude D .k x,0,by omega,
    (continuous_magnitude D .k).mul (continuous_magnitude D .k),pair_k D,?_⟩
  funext x
  refine (he'.map (fun b => magnitude D b x)).prod_eq.trans ?_
  rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
  dsimp only [prod]
  ac_rfl

include h hB h₀ hm hf in
theorem products (l : List Factor) (hl : weight l ∈ Icc 2 (m+2)) :
    eLpNorm (prod D l) 2 μ ≤ ENNReal.ofReal (constant m r S N B) * D.P m := by
  obtain ⟨t,f,b,hw,hc,hs,he⟩ := choose_input D l hl.1
  have hh : weight t + b ≤ m := by have := hl.2; omega
  have hu := multiply D h hB h₀ hm hf t hh hc hs
  refine le_trans ?_ (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  rw [he,ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans (cost_ge D h hB m)) _),
    ENNReal.ofReal_pow (zero_le_one.trans (cost_ge D h hB m))]
  exact hu.trans (mul_le_mul' (mul_le_mul_left
    (pow_le_pow_right₀ (ENNReal.one_le_ofReal.mpr (cost_ge D h hB m)) (by omega)) _) (D.P_mono hh))

end Curvature.Terminal.InitialProducts
