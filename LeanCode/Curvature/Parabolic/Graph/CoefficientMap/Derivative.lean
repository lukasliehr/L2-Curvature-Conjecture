import Curvature.Parabolic.Graph.CoefficientMap.Directions

/-!
# A uniform bound for each coefficient derivative word
-/

open Filter Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Parabolic.Graph.Coefficient

open RicciCoordinates (grad)
open Sobolev (axis directional coordinateDirections MultiIndex)
set_option synthInstance.maxSize 512

variable {g k : Field} {R M ρ : ℝ} {n : ℕ} (h : Data R g k)

theorem direction_derivative {l : List Source} (hl : ∀ x ∈ l, Allowed x) (hp : 0 < l.length)
    (w : Source) : ‖directional l direction w‖ ≤ 1 := by
  rcases l with _|⟨v,l⟩
  · simp at hp
  rcases l with _|⟨u,l⟩
  · change ‖fderiv ℝ direction w v‖ ≤ 1
    rw [direction.hasFDerivAt.fderiv]
    exact (hl v List.mem_cons_self).2
  · rw [directional]
    have hc : ∀ r : List Source, 0 < r.length → ∃ b, directional r direction = fun _ => b := by
      intro r
      induction r with
      | nil => simp
      | cons a r ih =>
        intro _
        by_cases hr : r = []
        · subst r
          exact ⟨direction a,funext fun x => DFunLike.congr_fun direction.hasFDerivAt.fderiv a⟩
        · obtain ⟨b,hb⟩ := ih (List.length_pos_iff.mpr hr)
          exact ⟨0,by simp [directional,hb]⟩
    obtain ⟨b,hb⟩ := hc (u :: l) (by simp)
    simp [hb]

include h

theorem matrix_derivative (hm : size (n+1) g k ≤ M)
    {l : List Source} (hl : ∀ x ∈ l, Allowed x) (hp : 0 < l.length) (hn : l.length ≤ n)
    (w : Source) (i : Slot) : ‖matrix i (directional l (J g k) w)‖ ≤ M := by
  have he : matrix i ∘ J g k = fields g k i ∘ position := funext (matrix_J h i)
  have hc : ContDiff ℝ ∞ (fields g k i) := by
    rcases i with a|b
    · exact (h.metric.fderiv_right (by simp)).clm_apply contDiff_const
    · fin_cases b
      · exact h.metric
      · exact h.tensor
  have hh : matrix i (directional l (J g k) w) =
      directional (l.map position) (fields g k i) (position w) :=
    congrFun (((directional_post (matrix i) (J_smooth h.metric h.tensor) l).symm.trans
      (congrArg (directional l) he)).trans (directional_pre position hc l)) w
  rw [hh]
  by_cases hz : 0 ∈ l.map position
  · rw [directional_zero _ hz,Pi.zero_apply,norm_zero]
    exact (size_nonneg _ _ _).trans hm
  obtain ⟨r,hr,he'⟩ := projected_words hl hz
  rw [he']
  exact fields_bound h hm r (hp.trans_eq hr.symm) (hr.trans_le hn) _ _

theorem J_derivative (hm : size (n+1) g k ≤ M)
    {l : List Source} (hl : ∀ x ∈ l, Allowed x) (hp : 0 < l.length) (hn : l.length ≤ n)
    (w : Source) : ‖directional l (J g k) w‖ ≤ 1+5*M := by
  have hd : P ∘ J g k = direction := rfl
  have he : ‖P (directional l (J g k) w)‖ ≤ 1 := by
    have hh : P (directional l (J g k) w) = directional l direction w :=
      congrFun ((directional_post P (J_smooth h.metric h.tensor) l).symm.trans
        (congrArg (directional l) hd)) w
    rw [hh]
    exact direction_derivative hl hp w
  have hf := matrix_derivative h hm hl hp hn w
  have hh : (∑ i, ‖D (directional l (J g k) w) i‖) ≤ 3*M := by
    simpa [D] using Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ => hf (.inl i))
  rw [input_norm]
  exact (add_le_add (add_le_add hh (add_le_add (hf (.inr 0)) (hf (.inr 1)))) he).trans_eq (by ring)

theorem word_bound (hg : deviation g ≤ 1/4) (hm : size (n+1) g k ≤ M)
    {l : List Source} (hl : ∀ x ∈ l, Allowed x) (hn : l.length ≤ n)
    {w : Source} (hp : ‖direction w‖ ≤ ρ) :
    ‖directional l (coeff ∘ J g k) w‖ ≤ partitionCost l.length ρ M := by
  suffices hh : ‖directional (List.ofFn l.get) (coeff ∘ J g k) w‖ ≤
      partitionCost l.length ρ M by simpa only [List.ofFn_get] using hh
  refine directional_bound (J_smooth h.metric h.tensor) (J_mem h) (J_compact h hg hm hp) l.get ?_
  intro m hm' hmn e
  apply J_derivative h hm _ (by simpa using hm') (by simpa using hmn.trans hn)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact hl _ (List.get_mem _ _)

end Curvature.Parabolic.Graph.Coefficient
