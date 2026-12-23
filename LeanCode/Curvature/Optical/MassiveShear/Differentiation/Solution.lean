import Curvature.Optical.MassiveShear.Differentiation.Weighted

/-!
# The regular solution in the optical chart

For `st:a19-massive-shear:differentiation`. When the systems with coefficients of order zero are
uniformly solvable from test functions, the equation with a right side of order `5/2` has a
classical solution. All its derivatives are square integrable against the weight `r`, and they
depend continuously on the time up to both caps.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff BoundedContinuousFunction
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)
open Sobolev (L2Class axis)

variable {B : Box} {W U₀ : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀] {β : U₀ →L[ℝ] W →L[ℝ] W}
    {A : Fin 2 → ℝ × (ℝ × X) × X → U₀} {B₀ : ℝ × (ℝ × X) × X → U₀} {f : ℝ × (ℝ × X) × X → W}

/-- A coefficient of order zero gives a uniform family. -/
theorem uniform_of_decay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (ℝ × X) × X → F} (hf : Decay B 0 f) (V : ℝ) :
    Uniform (region B V ×ˢ univ) fun (p : (ℝ × X) × X) (z : Icc 0 B.S × X) =>
      f (z.1,(p.1.1,z.2+p.2),p.1.2) :=
  ((Tame.of_decay hf le_rfl V).uniform ((region_open B V).prod isOpen_univ)).congr
    fun p _ z => by rw [Real.rpow_zero,one_smul]

/-- The zero order coefficient after conjugation by the dilated weight. -/
def conjugate (ε : ℝ) (A : Fin 2 → ℝ × (ℝ × X) × X → U₀) (B₀ : ℝ × (ℝ × X) × X → U₀)
    (w : ℝ × (ℝ × X) × X) : U₀ := B₀ w + ∑ i, (-slope ε (axis i) w.2.1.2) • A i w

omit [CompleteSpace W] in
theorem conjugate_action (ε : ℝ) (w : ℝ × (ℝ × X) × X) (v : W) (g : Fin 2 → W) :
    ∑ i, β (A i w) ((wide ε w.2.1.2)⁻¹ • (g i + (-slope ε (axis i) w.2.1.2) • v)) +
      β (B₀ w) ((wide ε w.2.1.2)⁻¹ • v) =
    (wide ε w.2.1.2)⁻¹ • (∑ i, β (A i w) (g i) + β (conjugate ε A B₀ w) v) := by
  simp only [conjugate,Fin.sum_univ_two,map_add,map_smul,add_apply,smul_apply,smul_add]
  abel

theorem decay_slope (ε : ℝ) (w : X) : Decay B 0 fun z => -slope ε w z.2.1.2 :=
  decay_profile (F := ℝ) (Ψ := fun p : ℝ × X => -(ε * (p.1 * inner ℝ p.2 w))) ε
    (contDiff_const.mul (slope_smooth w)).neg

/-- The uniform solvability of the original system gives that of the conjugated system. -/
theorem conjugate_solvable (hA : ∀ i, Decay B 0 (A i)) (hB : Decay B 0 B₀) {V C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t ∈ Icc 0 B.S, ∀ q ∈ region B V, Core β (fun i y => A i (t,(q.1,y),q.2))
      (fun y => B₀ (t,(q.1,y),q.2)) C) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q ∈ region B V,
        ∀ t : Icc 0 B.S, ∀ (a : Fin 2 → X →ᵇ U₀) (b : X →ᵇ U₀),
          (∀ i y, a i y = A i (t,(q.1,y),q.2)) →
          (∀ y, b y = conjugate ε A B₀ (t,(q.1,y),q.2)) → Solvable β a b (2*C) := by
  choose D h₀ hD using fun i => (hA i).bound 0 V
  have hDs : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => h₀ i
  let ε : ℝ := min 1 (1 / (2 * (C * (‖β‖ * ∑ i, D i) + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε' : C * (‖β‖ * (ε * ∑ i, D i)) ≤ 1/2 := by
    have h₁ : 0 ≤ C * (‖β‖ * ∑ i, D i) := by positivity
    have h₂ : ε ≤ 1 / (2 * (C * (‖β‖ * ∑ i, D i) + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₂
    nlinarith
  obtain ⟨g,-,hg⟩ := uniform_of_decay hB V
  refine ⟨ε,hε,min_le_left _ _,fun q hq t a b ha hb => ?_⟩
  let b₀ : X →ᵇ U₀ := slice U₀ t (g (q,0))
  have hb₀ (y : X) : b₀ y = B₀ (t,(q.1,y),q.2) :=
    (hg (q,0) ⟨hq,mem_univ _⟩ (t,y)).trans (by simp only [add_zero])
  refine ((h t t.2 q hq).solvable β ha hb₀ hC).perturb β hC ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg β)) hC).trans hε'
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_
  rw [BoundedContinuousFunction.sub_apply,hb,hb₀,conjugate,add_sub_cancel_left,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,norm_neg,Real.norm_eq_abs]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hε.le
  · exact (slope_le hε.le (axis i) y).trans_eq (by rw [Sobolev.norm_axis,mul_one])
  · have h₁ := hD i t t.2 (q.1,y) hq.1.le q.2 (interior_subset hq.2)
    rwa [norm_iteratedFDeriv_zero,neg_zero,Real.rpow_zero,mul_one] at h₁

/-- The classical solution in the optical chart with its weighted derivatives. -/
theorem weighted_solution (hA : ∀ i, Decay B 0 (A i)) (hB : Decay B 0 B₀) (hf : Decay B (5/2) f)
    {V C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ Icc 0 B.S, ∀ q ∈ region B V,
      Core β (fun i y => A i (t,(q.1,y),q.2)) (fun y => B₀ (t,(q.1,y),q.2)) C) :
    ∃ u : (ℝ × X) × X → C(Icc 0 B.S,W), Weighted (region B V) u ∧ ∀ q ∈ region B V,
      ∀ (t : Icc 0 B.S) (y : X),
        ∑ i, β (A i (t,(q.1,y),q.2)) (fderiv ℝ (fun y => u (q,y) t) y (axis i)) +
          β (B₀ (t,(q.1,y),q.2)) (u (q,y) t) = f (t,(q.1,y),q.2) := by
  obtain ⟨ε,hε,hε',hs⟩ := conjugate_solvable hA hB hC h
  have hO := region_open B V
  have hB' : Uniform (region B V ×ˢ univ) fun (p : (ℝ × X) × X) (z : Icc 0 B.S × X) =>
      conjugate ε A B₀ (z.1,(p.1.1,z.2+p.2),p.1.2) :=
    (uniform_of_decay hB V).add (Uniform.sum _ fun i =>
      (uniform_of_decay (decay_slope ε (axis i)) V).bilinear (.lsmul ℝ ℝ)
        (uniform_of_decay (hA i) V))
  have hf' : Decay B (3/2) fun w => wide ε w.2.1.2 • f w := by
    have := decay_smul (decay_wide hε.le hε') hf
    norm_num at this
    exact this
  have hD : Data β (region B V) (fun i (t : Icc 0 B.S) p => A i (t,(p.1.1,p.2),p.1.2))
      (fun t p => conjugate ε A B₀ (t,(p.1.1,p.2),p.1.2))
      (fun (t : Icc 0 B.S) p => wide ε p.2 • f (t,(p.1.1,p.2),p.1.2))
      (fun y => weight y ^ (-(3/2 : ℝ))) :=
    { isOpen := hO
      first := fun i => uniform_of_decay (hA i) V
      zero := hB'
      weight := weight_memLp
      continuous := weight_smooth.continuous.rpow_const fun y => Or.inl (weight_pos y).ne'
      pos := fun y => weight_rpow_pos y _
      source := ((Tame.of_decay hf' (by norm_num) V).uniform (hO.prod isOpen_univ)).congr
        fun p _ z => by dsimp only; rw [Real.rpow_neg (weight_pos _).le,inv_inv]
      solvable := fun q hq => ⟨2*C,fun t a b ha hb => hs q hq t a b ha hb⟩ }
  obtain ⟨V',F,hF,he⟩ := hD.solve
  refine ⟨fun p => (wide ε p.2)⁻¹ • F p,⟨ε,hε,hε',V',F,hF,fun _ _ _ => rfl⟩,fun q hq t y => ?_⟩
  have h₁ (i : Fin 2) : fderiv ℝ (fun y => ((wide ε y)⁻¹ • F (q,y)) t) y (axis i) =
      (wide ε y)⁻¹ • (fderiv ℝ (fun y => F (q,y) t) y (axis i) +
        (-slope ε (axis i) y) • F (q,y) t) := by
    have h₂ := Weighted.quotient_fderiv (ε := ε) (F := F) (p := (q,y))
      ((hF.smooth.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩)).differentiableAt
        (by simp)) (0,axis i)
    have h₃ : DifferentiableAt ℝ (fun p : (ℝ × X) × X => (wide ε p.2)⁻¹ • F p) (q,y) :=
      (((wide_smooth ε).comp contDiff_snd).inv fun p =>
        (wide_pos ε p.2).ne').contDiffAt.differentiableAt (by simp) |>.smul
        ((hF.smooth.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hq,mem_univ _⟩)).differentiableAt
          (by simp))
    let E : C(Icc 0 B.S,W) →L[ℝ] W := ContinuousMap.evalCLM ℝ t
    have h₄ : HasFDerivAt (fun y => E ((wide ε y)⁻¹ • F (q,y))) (E.comp
        ((fderiv ℝ (fun p : (ℝ × X) × X => (wide ε p.2)⁻¹ • F p) (q,y)).comp
          (.inr ℝ (ℝ × X) X))) y :=
      E.hasFDerivAt.comp y (h₃.hasFDerivAt.comp y (hasFDerivAt_prodMk_right q y))
    change fderiv ℝ (fun y => E ((wide ε y)⁻¹ • F (q,y))) y (axis i) = _
    rw [h₄.fderiv]
    refine (congrArg (fun k : C(Icc 0 B.S,W) => k t) h₂).trans ?_
    rw [hF.fderiv_right hO hq]
    rfl
  dsimp only
  simp only [h₁]
  refine (conjugate_action ε (t,(q.1,y),q.2) (F (q,y) t) _).trans ?_
  rw [he q hq t y,inv_smul_smul₀ (wide_pos ε y).ne']

end Curvature.Optical.MassiveShear.Differentiation
