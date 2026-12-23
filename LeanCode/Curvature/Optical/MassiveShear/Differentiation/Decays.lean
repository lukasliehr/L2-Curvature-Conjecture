import Curvature.Optical.MassiveShear.Coefficients.Statement
import Curvature.Optical.MassiveShear.Differentiation.Bounded
import Curvature.Optical.MassiveShear.Differentiation.Profile

/-!
# Uniform families of decaying coefficients

For `st:a19-massive-shear:differentiation`. A coefficient of the optical chart which decays with all
its derivatives in the level, the plane variable and the angle gives a family that is smooth under
translations of the plane, with uniform bounds. The decay is kept as a weight, because the weights
at `y` and `y+a` are comparable for bounded `a`.
-/

open Set Filter
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear.Differentiation

open Sharp (X)

/-- The interior jets of a function which is smooth up to the ends of a parameter interval. -/
theorem jets_smooth {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set P} {O : Set E} (hA : UniqueDiffOn ℝ A) (hO : IsOpen O) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : P × E → F},
      ContDiffOn ℝ ∞ g (A ×ˢ O) →
      ContDiffOn ℝ ∞ (fun q : P × E => iteratedFDeriv ℝ n (fun e => g (q.1,e)) q.2) (A ×ˢ O) := by
  induction n with
  | zero =>
    intro F _ _ g hg
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp_contDiffOn hg
  | succ n ih =>
    intro F _ _ g hg
    have h₁ := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.contDiff.comp_contDiffOn
      (n := ∞) (ih (partial_smooth hA hO hg))
    refine h₁.congr fun q hq => ?_
    rw [iteratedFDeriv_succ_eq_comp_right]
    rfl

/-- The exchange of the displacement and the angle. -/
def reorder : (ℝ × X) × X ≃ₗᵢ[ℝ] (ℝ × X) × X where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := max_right_comm _ _ _

/-- The parameters: a bounded set of levels and the interior angles. -/
def region (B : Box) (V : ℝ) : Set (ℝ × X) := {q | |q.1| < V ∧ q.2 ∈ interior B.K}

theorem region_open (B : Box) (V : ℝ) : IsOpen (region B V) :=
  (isOpen_lt (by fun_prop : Continuous fun q : ℝ × X => |q.1|) continuous_const).inter
    (isOpen_interior.preimage continuous_snd)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {B : Box} {s s' : ℝ}

theorem smooth_at {f : ℝ × (ℝ × X) × X → F} (hf : Decay B s f) {t : ℝ} (ht : t ∈ Icc 0 B.S) :
    ContDiffOn ℝ ∞ (fun q => f (t,q)) (univ ×ˢ B.W) :=
  hf.smooth.comp (contDiff_prodMk_right t).contDiffOn fun _ hq => ⟨ht,hq⟩

theorem region_mem {V : ℝ} {q : ℝ × X} (hq : q ∈ region B V) (y : X) :
    ((q.1,y),q.2) ∈ (univ : Set (ℝ × X)) ×ˢ B.W :=
  ⟨mem_univ _,B.subset (interior_subset hq.2)⟩

theorem decay_smul {c : ℝ × (ℝ × X) × X → ℝ} {f : ℝ × (ℝ × X) × X → F} (hc : Decay B s c)
    (hf : Decay B s' f) : Decay B (s+s') fun w => c w • f w where
  smooth := hc.smooth.smul hf.smooth
  bound m V := by
    choose C h₀ hC using fun k => hc.bound k V
    choose C' h₀' hC' using fun k => hf.bound k V
    refine ⟨∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * C i * C' (m-i),
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₀ i)) (h₀' _),
      fun t ht w hw ϑ hϑ => ?_⟩
    have ho : IsOpen ((univ : Set (ℝ × X)) ×ˢ B.W) := isOpen_univ.prod B.isOpen
    have hm : (w,ϑ) ∈ (univ : Set (ℝ × X)) ×ˢ B.W := ⟨mem_univ _,B.subset hϑ⟩
    have h₁ := norm_iteratedFDerivWithin_smul_le (smooth_at hc ht) (smooth_at hf ht)
      ho.uniqueDiffOn hm (n := m) (by exact_mod_cast le_top)
    simp only [iteratedFDerivWithin_of_isOpen _ ho hm] at h₁
    refine h₁.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h₂ := mul_le_mul (hC i t ht w hw ϑ hϑ) (hC' (m-i) t ht w hw ϑ hϑ) (norm_nonneg _)
      (mul_nonneg (h₀ i) (weight_rpow_pos w.2 _).le)
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans_eq ?_
    rw [← weight_mul]
    ring

/-- A function of the plane variable alone. -/
theorem decay_planar {c : X → F} (hc : ContDiff ℝ ∞ c)
    (hb : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖iteratedFDeriv ℝ n c y‖ ≤ C * weight y ^ (-s)) :
    Decay B s fun w => c w.2.1.2 where
  smooth := (hc.comp (by fun_prop : ContDiff ℝ ∞ fun w : ℝ × (ℝ × X) × X => w.2.1.2)).contDiffOn
  bound m V := by
    let L : (ℝ × X) × X →L[ℝ] X :=
      (ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.fst ℝ (ℝ × X) X)
    obtain ⟨C,h₀,hC⟩ := hb m
    refine ⟨C * ∏ _i : Fin m, ‖L‖,by positivity,fun t ht w hw ϑ hϑ => ?_⟩
    change ‖iteratedFDeriv ℝ m (c ∘ L) (w,ϑ)‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hc _ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hC w.2) (by positivity)).trans_eq ?_
    ring

/-- The dilated weight has order `-1`. -/
theorem decay_wide {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    Decay B (-1) fun w => wide ε w.2.1.2 := by
  refine decay_planar (wide_smooth ε) fun n => ?_
  simp only [neg_neg,Real.rpow_one]
  cases n with
  | zero =>
    refine ⟨1,zero_le_one,fun y => ?_⟩
    rw [norm_iteratedFDeriv_zero,one_mul,Real.norm_of_nonneg (wide_pos ε y).le]
    exact wide_le h₀ h₁ y
  | succ n =>
    have h₂ : ContDiff ℝ ∞ fun p : ℝ × X => ε • innerSL ℝ p.2 :=
      ((innerSL ℝ).contDiff.comp contDiff_snd).const_smul ε
    obtain ⟨C,hC⟩ := wide_bounds ε h₂ n
    refine ⟨|C|,abs_nonneg C,fun y => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv,funext fun y => (wide_fderiv ε y).fderiv]
    exact ((hC y).trans (le_abs_self C)).trans (le_mul_of_one_le_right (abs_nonneg C)
      (one_le_weight y))

/-- A smooth function of the dilated profile has order zero. -/
theorem decay_profile (ε : ℝ) {Ψ : ℝ × X → F} (hΨ : ContDiff ℝ ∞ Ψ) :
    Decay B 0 fun w => Ψ (profile (ε • w.2.1.2)) := by
  refine decay_planar (c := fun y => Ψ (profile (ε • y)))
    (hΨ.comp (profile_smooth.comp (contDiff_const_smul ε))) fun n => ?_
  obtain ⟨C,hC⟩ := wide_bounds ε hΨ n
  refine ⟨|C|,abs_nonneg C,fun y => ?_⟩
  rw [neg_zero,Real.rpow_zero,mul_one]
  exact (hC y).trans (le_abs_self C)

/-- Weights at neighbouring points are comparable. -/
theorem weight_shift (y a : X) : weight y ≤ √2 * weight a * weight (y+a) := by
  rw [weight,weight,weight,← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h₁ : ‖y‖ ≤ ‖y+a‖ + ‖a‖ := by simpa using norm_sub_le (y+a) a
  have h₂ : ‖y‖^2 ≤ 2 * ‖y+a‖^2 + 2 * ‖a‖^2 := by
    nlinarith [norm_nonneg y,norm_nonneg (y+a),norm_nonneg a,sq_nonneg (‖y+a‖ - ‖a‖)]
  nlinarith [sq_nonneg (‖y+a‖ * ‖a‖)]

/-- The translates of a decaying coefficient, normalized by the weight, form a tame family. -/
theorem Tame.of_decay {f : ℝ × (ℝ × X) × X → F} (hf : Decay B s f) (hs : 0 ≤ s) (V : ℝ) :
    Tame (region B V ×ˢ univ) fun (p : (ℝ × X) × X) (z : Icc 0 B.S × X) =>
      weight z.2 ^ s • f (z.1,(p.1.1,z.2+p.2),p.1.2) := by
  let c (y : X) : (ℝ × X) × X := ((0,y),0)
  have he (p : (ℝ × X) × X) (y : X) : reorder p + c y = ((p.1.1,y+p.2),p.1.2) := by
    refine Prod.ext (Prod.ext (add_zero _) (add_comm _ _)) (add_zero _)
  have ho : IsOpen ((univ : Set (ℝ × X)) ×ˢ B.W) := isOpen_univ.prod B.isOpen
  have hm (p : (ℝ × X) × X) (hp : p ∈ region B V ×ˢ (univ : Set X)) (y : X) :
      ((p.1.1,y+p.2),p.1.2) ∈ (univ : Set (ℝ × X)) ×ˢ B.W := region_mem hp.1 _
  have hsm (z : Icc 0 B.S × X) : ContDiffOn ℝ ∞ (fun p : (ℝ × X) × X =>
      f (z.1,(p.1.1,z.2+p.2),p.1.2)) (region B V ×ˢ univ) :=
    (smooth_at hf z.1.2).comp (g := fun q => f (z.1,q)) (by fun_prop : ContDiff ℝ ∞
      fun p : (ℝ × X) × X => ((p.1.1,z.2+p.2),p.1.2)).contDiffOn fun p hp => hm p hp z.2
  have hj (n : ℕ) (p : (ℝ × X) × X) (hp : p ∈ region B V ×ˢ (univ : Set X)) (z : Icc 0 B.S × X) :
      iteratedFDeriv ℝ n (fun p : (ℝ × X) × X => weight z.2 ^ s • f (z.1,(p.1.1,z.2+p.2),p.1.2)) p =
        weight z.2 ^ s • (iteratedFDeriv ℝ n (fun q => f (z.1,q))
          ((p.1.1,z.2+p.2),p.1.2)).compContinuousLinearMap fun _ =>
            reorder.toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [iteratedFDeriv_const_smul_apply' (((hsm z).contDiffAt (((region_open B V).prod
      isOpen_univ).mem_nhds hp)).of_le (by exact_mod_cast le_top))]
    congr 1
    have h₁ := reorder.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
      (fun q => f (z.1,q + c z.2)) uniqueDiffOn_univ (x := p) (mem_univ _) n
    rw [preimage_univ,iteratedFDerivWithin_univ,iteratedFDerivWithin_univ] at h₁
    have h₂ : iteratedFDeriv ℝ n (fun q => f (z.1,q + c z.2)) (reorder p) =
        iteratedFDeriv ℝ n (fun q => f (z.1,q)) (reorder p + c z.2) :=
      iteratedFDeriv_comp_add_right (f := fun q => f (z.1,q)) n (c z.2) (reorder p)
    refine Eq.trans ?_ (h₁.trans ?_)
    · exact congrArg (fun k => iteratedFDeriv ℝ n k p) (funext fun p => by
        change f (z.1,(p.1.1,z.2+p.2),p.1.2) = f (z.1,reorder p + c z.2)
        rw [he])
    · change (iteratedFDeriv ℝ n (fun q => f (z.1,q + c z.2)) (reorder p)).compContinuousLinearMap
        _ = _
      rw [h₂,he]
  refine ⟨fun z => contDiffOn_const.smul (hsm z),fun n p hp => ?_,fun n p hp => ?_⟩
  · have h₁ := jets_smooth (uniqueDiffOn_Icc B.pos) ho n hf.smooth
    have h₂ : Continuous fun z : Icc 0 B.S × X =>
        iteratedFDeriv ℝ n (fun q => f (z.1,q)) ((p.1.1,z.2+p.2),p.1.2) :=
      h₁.continuousOn.comp_continuous (f := fun z : Icc 0 B.S × X =>
        (z.1.1,((p.1.1,z.2+p.2),p.1.2))) (by fun_prop) fun z => ⟨z.1.2,hm p hp z.2⟩
    have h₃ : Continuous fun z : Icc 0 B.S × X => weight z.2 ^ s :=
      (weight_smooth.continuous.comp continuous_snd).rpow_const fun z =>
        Or.inl (weight_pos z.2).ne'
    refine (h₃.smul ((ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ => reorder.toContinuousLinearEquiv.toContinuousLinearMap)).continuous.comp
        h₂)).congr fun z => ?_
    exact (hj n p hp z).symm
  · obtain ⟨C,h₀,hC⟩ := hf.bound n V
    refine ⟨C * (√2 * (weight p.2 + 1)) ^ s *
      ∏ _i : Fin n, ‖reorder.toContinuousLinearEquiv.toContinuousLinearMap‖,?_⟩
    have h₁ : ∀ᶠ q : (ℝ × X) × X in 𝓝 p, weight q.2 < weight p.2 + 1 :=
      ((weight_smooth.continuous.comp continuous_snd).tendsto p).eventually_lt_const
        (lt_add_one _)
    filter_upwards [h₁,((region_open B V).prod isOpen_univ).mem_nhds hp] with q hq hq' z
    rw [hj n q hq' z,norm_smul,Real.norm_of_nonneg (weight_rpow_pos z.2 s).le]
    have h₂ := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (fun q => f (z.1,q)) ((q.1.1,z.2+q.2),q.1.2))
      fun _ => reorder.toContinuousLinearEquiv.toContinuousLinearMap).trans
        (mul_le_mul_of_nonneg_right (hC z.1 z.1.2 (q.1.1,z.2+q.2) hq'.1.1.le q.1.2
          (interior_subset hq'.1.2)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h₂ (weight_rpow_pos z.2 s).le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ h₀
    change weight z.2 ^ s * weight (z.2+q.2) ^ (-s) ≤ _
    rw [Real.rpow_neg (weight_pos _).le,← div_eq_mul_inv,← Real.div_rpow (weight_pos _).le
      (weight_pos _).le]
    refine Real.rpow_le_rpow (div_nonneg (weight_pos _).le (weight_pos _).le) ?_ hs
    rw [div_le_iff₀ (weight_pos _)]
    refine (weight_shift z.2 q.2).trans (mul_le_mul_of_nonneg_right ?_ (weight_pos _).le)
    exact mul_le_mul_of_nonneg_left hq.le (Real.sqrt_nonneg 2)

end Curvature.Optical.MassiveShear.Differentiation
