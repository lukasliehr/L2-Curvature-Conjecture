import Curvature.Initial.Cap.Outer.Comparison

/-!
# Bounds for all constant metric references

For `st:fd096-3:outer-integrals`, derivatives of the reference
covector are uniformly bounded on the sphere and vanish whenever
one direction is spatial. Estimate them at spatial position zero,
using the ambient homogeneous extension.
-/

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.Cap.Outer
open Sobolev (directional axis)
open Angular (Sphere)
open RicciCoordinates (Mat)
open CapArea (Frame)
variable {w : Sphere} {x : X}

theorem unit_direction (b : Frame w) (i : Dir) : ‖direction b i‖ = 1 := by
  rcases i with i|i
  · simp [direction,horizontal,Prod.norm_def,Sobolev.norm_axis]
  change ‖vertical (b i).val‖ = 1
  rw [vertical,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact b.norm_eq_one i

theorem angle_only {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : X → E} (hg : ContDiffOn ℝ ∞ (fun z : Pair => g z.2) Ω)
    (b : Frame w) (l : List Dir) (x : X) :
    test b l (fun z => g z.2) (x,w.val) = test b l (fun z => g z.2) (0,w.val) := by
  obtain ⟨s,t,he,_⟩ := separate l
  rw [test_perm hg b he x,test_perm hg b he 0]
  cases s with
  | nil => exact (angle_test hg b t x).trans (angle_test hg b t 0).symm
  | cons i l =>
    change test b (.inl i :: (spaceList l ++ angleList t)) _ _ =
      test b (.inl i :: (spaceList l ++ angleList t)) _ _
    rw [constant_spatial hg,constant_spatial hg]

theorem omega_bound :
    ∃ B : ℝ, 4 ≤ B ∧ ∀ {w : Sphere} (b : Frame w) (x : X) (l : List Dir),
      l.length ≤ 2 → ‖test b l omegaVec (x,w.val)‖ ≤ B := by
  let T := ({0} : Set X) ×ˢ Metric.sphere (0:X) 1
  have ht : IsCompact T := isCompact_singleton.prod (isCompact_sphere _ _)
  have hs : T ⊆ Ω := fun z hz => ne_zero_of_mem_unit_sphere ⟨z.2,hz.2⟩
  have h₁ := smooth_omega.fderiv_of_isOpen opened (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have h₂ := h₁.fderiv_of_isOpen opened (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn (h₁.continuousOn.mono hs)
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn (h₂.continuousOn.mono hs)
  refine ⟨max 4 (max A B),le_max_left _ _,?_⟩
  intro w b x l hl
  have hz : ((0:X),w.val) ∈ T := ⟨rfl,w.property⟩
  rw [show test b l omegaVec (x,w.val) = test b l omegaVec (0,w.val) from
    angle_only (g := fun y => (Coercivity.radial y).val) smooth_omega b l x]
  rcases l with _|⟨i,_|⟨j,_|⟨k,l⟩⟩⟩
  · change ‖(Coercivity.radial w.val).val‖ ≤ _
    rw [Coercivity.radial_unit,norm_eq_of_mem_sphere]
    exact (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  · change ‖fderiv ℝ omegaVec (0,w.val) (direction b i)‖ ≤ _
    refine ((fderiv ℝ omegaVec _).le_opNorm _).trans ?_
    rw [unit_direction,mul_one]
    exact (hA _ hz).trans ((le_max_left _ _).trans (le_max_right _ _))
  · change ‖directional [direction b i,direction b j] omegaVec (0,w.val)‖ ≤ _
    rw [second (smooth_omega.contDiffAt (opened.mem_nhds (mem 0 w)))]
    let L := fderiv ℝ (fderiv ℝ omegaVec) (0,w.val)
    refine ((L _).le_opNorm _).trans ?_
    rw [unit_direction,mul_one]
    refine (L.le_opNorm _).trans ?_
    rw [unit_direction,mul_one]
    exact (hB _ hz).trans ((le_max_right _ _).trans (le_max_right _ _))
  · simp at hl

private theorem test_constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ} (v : E) (hv : ‖v‖ ≤ B) (b : Frame w) (l : List Dir) (hl : l.length ≤ 2) (x : X) :
    ‖test b l (fun _ => v) (x,w.val)‖ ≤ B := by
  refine test_space (f := fun _ => v) contDiff_const ((norm_nonneg _).trans hv) ?_ b hl
  intro a _
  cases a with
  | nil => exact hv
  | cons i a =>
    rw [directional_zero _ _ _ (by simp),norm_zero]
    exact (norm_nonneg _).trans hv

theorem model_bound :
    ∃ B : ℝ, 4 ≤ B ∧ ∀ {M : Mat 3}, M ∈ admissible →
      ∀ {w : Sphere} (b : Frame w) (x : X) (l : List Dir),
        l.length ≤ 2 → ‖test b l (model M) (x,w.val)‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := omega_bound
  refine ⟨B,hB,?_⟩
  intro M hM w b x l hl
  have he := model_smooth M
  refine test_prod he (test_prod he.fst ?_ (h b x l hl)) ?_
  · exact test_constant M ((admissible_norm hM).trans hB) b l hl x
  · exact test_constant (0 : RicciCoordinates.Jet 3 × (I → I → ℝ) × Mat 3)
      (by rw [norm_zero]; linarith) b l hl x

end Curvature.Initial.Cap.Outer
