import Curvature.ProductSlab.Completed.FacePairs
import Curvature.ProductSlab.Completed.Completion

/-!
# Limits of the slice norms and of the source norms

For `st:restart:completed-wave:evolution`. The geometric norms of the slices satisfy the triangle
inequality and are bounded by the norms of `E₀` and `E_*` uniformly in time, so their suprema
converge along uniformly convergent paths. The source norms `∫‖F(t)‖₂dt`, `‖dF‖_{L²(dV)}` and
`∫‖dF(t)‖₂dt` converge with the sources, and the last one is at most `√(2|I|)` times the second.
-/

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Topology ENNReal Curvature.Sobolev.Homogeneous
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalizedPhase.Interval
open _root_.Curvature.Sobolev (Gradient)
open Restart.Completed (HomOne Square Energy Graph cov length leafVolume leafVolume_ac sizeZ
  sizeOne sizeTwo energy_equivalence graph_equivalence)

section General

variable {X I : Type*} [NormedAddCommGroup X] {c : ℝ≥0∞}

/-- A size with the triangle inequality and a bound by the norm is continuous. -/
theorem point_limit {G : X → ℝ≥0∞} (hc : c ≠ ⊤) (h₁ : ∀ u v, G u ≤ G v + G (u - v))
    (h₂ : ∀ u, G u ≤ c * ‖u‖ₑ) {Y : ℕ → X} {y : X} (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => G (Y j)) atTop (𝓝 (G y)) := by
  refine error_limit (e := fun j => c * ‖Y j - y‖ₑ) (fun j => ?_) (fun j => ?_)
    (null_mul hc (enorm_null hY))
  · exact (h₁ _ y).trans (add_le_add_right (h₂ _) _)
  · refine (h₁ _ (Y j)).trans (add_le_add_right ((h₂ _).trans_eq ?_) _)
    rw [enorm_sub_rev]

/-- The suprema of such sizes with a uniform bound converge along uniformly convergent paths. -/
theorem size_limit [TopologicalSpace I] [CompactSpace I] {G : I → X → ℝ≥0∞} (hc : c ≠ ⊤)
    (h₁ : ∀ i u v, G i u ≤ G i v + G i (u - v)) (h₂ : ∀ i u, G i u ≤ c * ‖u‖ₑ) {Y : ℕ → C(I,X)}
    {y : C(I,X)} (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun j => ⨆ i, G i (Y j i)) atTop (𝓝 (⨆ i, G i (y i))) := by
  refine supremum_limit (e := fun j i => c * ‖Y j i - y i‖ₑ) (fun j i => ?_) (fun j i => ?_) ?_
  · exact (h₁ i _ (y i)).trans (add_le_add_right (h₂ i _) _)
  · refine (h₁ i _ (Y j i)).trans (add_le_add_right ((h₂ i _).trans_eq ?_) _)
    rw [enorm_sub_rev]
  · refine null_of_le (null_mul hc (enorm_null hY)) fun j => iSup_le fun i => mul_le_mul_right ?_ c
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((Y j - y).norm_coe_le_norm i)

/-- The triangle inequality for the seminorm of a dominated field. -/
theorem seminorm_triangle {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {u v w : α → E} (hv : Measurable fun q => ‖v q‖ₑ)
    (hw : Measurable fun q => ‖w q‖ₑ) (h : ∀ q, ‖u q‖ₑ ≤ ‖v q‖ₑ + ‖w q‖ₑ) :
    eLpNorm u 2 μ ≤ eLpNorm v 2 μ + eLpNorm w 2 μ := by
  have h₁ := eLpNorm_add_le (μ := μ) hv.aestronglyMeasurable hw.aestronglyMeasurable one_le_two
  rw [eLpNorm_enorm v,eLpNorm_enorm w] at h₁
  exact (eLpNorm_mono_enorm fun q => (h q).trans_eq (enorm_eq_self _).symm).trans h₁

end General

variable {S : ℝ} {D : Data S} {W : Window S} {Λ K ε M η : ℝ}

section Slices

theorem square_triangle (G : Space → Chart.Form Space) (u v : Square ℂ) :
    eLpNorm u 2 (leafVolume G) ≤ eLpNorm v 2 (leafVolume G) +
      eLpNorm ((u - v : Square ℂ) : Space → ℂ) 2 (leafVolume G) := by
  have hm (w : Square ℂ) : AEStronglyMeasurable w (leafVolume G) :=
    (Lp.aestronglyMeasurable w).mono_ac leafVolume_ac
  have he : (u : Space → ℂ) =ᵐ[leafVolume G]
      (v : Space → ℂ) + ((u - v : Square ℂ) : Space → ℂ) := by
    filter_upwards [leafVolume_ac.ae_le (Lp.coeFn_sub u v)] with x hx
    rw [Pi.add_apply,hx,Pi.sub_apply,add_sub_cancel]
  rw [eLpNorm_congr_ae he]
  exact eLpNorm_add_le (hm _) (hm _) (by norm_num)

variable (hc : CommonChart D W Λ K ε M η) (t : W.J) {θ : Ioc (0:ℝ) 1}
include hc

theorem CommonChart.sizeZ_triangle (u v : HomOne) :
    sizeZ (D.leaf t) u ≤ sizeZ (D.leaf t) v + sizeZ (D.leaf t) (u - v) :=
  gradientSize_triangle (hc.leaf_slice t).elliptic (hc.leaf_slice t).positive.toIsMetricOn u v

theorem CommonChart.sizeZ_le (u : HomOne) :
    sizeZ (D.leaf t) u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖u‖ₑ :=
  (gradientSize_equiv (hc.leaf_slice t).elliptic u).1

theorem CommonChart.sizeOne_triangle (u v : Energy) :
    sizeOne (D.leaf t) u ≤ sizeOne (D.leaf t) v + sizeOne (D.leaf t) (u - v) :=
  (add_le_add (hc.sizeZ_triangle t u.fst v.fst) (square_triangle _ u.snd v.snd)).trans_eq
    (add_add_add_comm _ _ _ _)

theorem CommonChart.sizeOne_le (u : Energy) :
    sizeOne (D.leaf t) u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖u‖ₑ := by
  have h := (energy_equivalence (hc.leaf_slice t) u).1
  rwa [ofReal_norm] at h

theorem CommonChart.sizeTwo_triangle (u v : Graph θ) :
    sizeTwo (D.leaf t) u ≤ sizeTwo (D.leaf t) v + sizeTwo (D.leaf t) (u - v) := by
  have h := hc.sizeZ_triangle t (Graph.velocity u) (Graph.velocity v)
  rw [← map_sub] at h
  exact (add_le_add (hc.hessSize_triangle t u v) h).trans_eq (add_add_add_comm _ _ _ _)

theorem CommonChart.sizeTwo_le (u : Graph θ) :
    sizeTwo (D.leaf t) u ≤ graphSize D W Λ * ‖u‖ₑ := by
  have h := (graph_equivalence (hc.leaf_slice t) u).1
  rw [ofReal_norm] at h
  exact le_self_add.trans h

omit hc in
/-- The size `‖d²φ‖₂ + ‖dTφ‖₂` of an element of `E_*` on a slice. -/
def Data.arraySize (D : Data S) (t : ℝ) (u : Graph θ) : ℝ≥0∞ :=
  D.secondSize t u + sizeZ (D.leaf t) (Graph.velocity u)

theorem CommonChart.arraySize_triangle (u v : Graph θ) :
    D.arraySize t u ≤ D.arraySize t v + D.arraySize t (u - v) := by
  have h := hc.sizeZ_triangle t (Graph.velocity u) (Graph.velocity v)
  rw [← map_sub] at h
  exact (add_le_add (second_triangle t u v) h).trans_eq (add_add_add_comm _ _ _ _)

theorem CommonChart.arraySize_le (u : Graph θ) :
    D.arraySize t u ≤ 2 * graphSize D W Λ * ‖u‖ₑ := by
  have h₁ := hc.second_le t u
  have h₂ : D.hessSize t u + sizeZ (D.leaf t) (Graph.velocity u) ≤ graphSize D W Λ * ‖u‖ₑ :=
    hc.sizeTwo_le t u
  calc D.arraySize t u ≤ 2 * D.hessSize t u + 2 * sizeZ (D.leaf t) (Graph.velocity u) :=
        add_le_add h₁ (le_mul_of_one_le_left' one_le_two)
    _ = 2 * (D.hessSize t u + sizeZ (D.leaf t) (Graph.velocity u)) := (mul_add _ _ _).symm
    _ ≤ 2 * (graphSize D W Λ * ‖u‖ₑ) := mul_le_mul_right h₂ _
    _ = _ := (mul_assoc _ _ _).symm

theorem CommonChart.graphZ_triangle (u v : Graph θ) : sizeZ (D.leaf t) (Graph.position u) ≤
    sizeZ (D.leaf t) (Graph.position v) + sizeZ (D.leaf t) (Graph.position (u - v)) := by
  rw [map_sub]
  exact hc.sizeZ_triangle t _ _

theorem CommonChart.graphZ_le (u : Graph θ) : sizeZ (D.leaf t) (Graph.position u) ≤
    ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖Graph.position (η := θ)‖ₑ * ‖u‖ₑ := by
  rw [mul_assoc]
  exact (hc.sizeZ_le t _).trans (mul_le_mul_right (ContinuousLinearMap.le_opENorm _ _) _)

end Slices

section Paths

variable (hc : CommonChart D W Λ K ε M η) (s : W.J) {θ : Ioc (0:ℝ) 1}
  {Y : ℕ → C(Icc W.a W.b,Energy)} {y : C(Icc W.a W.b,Energy)} (hY : Tendsto Y atTop (𝓝 y))
  {V : ℕ → C(Icc W.a W.b,Graph θ)} {v : C(Icc W.a W.b,Graph θ)} (hV : Tendsto V atTop (𝓝 v))
include hc

omit hc in
theorem graphSize_ne_top : graphSize D W Λ ≠ ⊤ := ENNReal.ofReal_ne_top

omit hc in
theorem point_tendsto {X : Type*} [NormedAddCommGroup X] {Y : ℕ → C(Icc W.a W.b,X)}
    {y : C(Icc W.a W.b,X)} (hY : Tendsto Y atTop (𝓝 y)) (s : W.J) :
    Tendsto (fun j => Y j s) atTop (𝓝 (y s)) :=
  ((continuous_eval_const (F := C(Icc W.a W.b,X)) s).tendsto y).comp hY

include hY in
theorem CommonChart.sizeOne_limit :
    Tendsto (fun j => ⨆ t : W.J, sizeOne (D.leaf t) (Y j t)) atTop
      (𝓝 (⨆ t : W.J, sizeOne (D.leaf t) (y t))) ∧
    Tendsto (fun j => sizeOne (D.leaf s) (Y j s)) atTop (𝓝 (sizeOne (D.leaf s) (y s))) :=
  ⟨size_limit (I := Icc W.a W.b) (G := fun t => sizeOne (D.leaf t)) ENNReal.ofReal_ne_top
      (fun t => hc.sizeOne_triangle t) (fun t => hc.sizeOne_le t) hY,
    point_limit ENNReal.ofReal_ne_top (hc.sizeOne_triangle s) (hc.sizeOne_le s)
      (point_tendsto hY s)⟩

include hV

theorem CommonChart.sizeTwo_limit :
    Tendsto (fun j => sizeTwo (D.leaf s) (V j s)) atTop (𝓝 (sizeTwo (D.leaf s) (v s))) :=
  point_limit graphSize_ne_top (hc.sizeTwo_triangle s) (hc.sizeTwo_le s) (point_tendsto hV s)

theorem CommonChart.arraySize_limit :
    Tendsto (fun j => ⨆ t : W.J, D.arraySize t (V j t)) atTop
      (𝓝 (⨆ t : W.J, D.arraySize t (v t))) :=
  size_limit (I := Icc W.a W.b) (G := fun t => D.arraySize t)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top graphSize_ne_top)
    (fun t => hc.arraySize_triangle t) (fun t => hc.arraySize_le t) hV

theorem CommonChart.position_limit :
    Tendsto (fun j => ⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (V j t))) atTop
      (𝓝 (⨆ t : W.J, sizeZ (D.leaf t) (Graph.position (v t)))) ∧
    Tendsto (fun j => sizeZ (D.leaf s) (Graph.position (V j s))) atTop
      (𝓝 (sizeZ (D.leaf s) (Graph.position (v s)))) := by
  have hn : ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ‖Graph.position (η := θ)‖ₑ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top
  exact ⟨size_limit (I := Icc W.a W.b) (G := fun t u => sizeZ (D.leaf t) (Graph.position u)) hn
      (fun t => hc.graphZ_triangle t) (fun t => hc.graphZ_le t) hV,
    point_limit hn (hc.graphZ_triangle s) (hc.graphZ_le s) (point_tendsto hV s)⟩

/-- The weighted graph supremum converges for every weight. -/
theorem CommonChart.weighted_limit (c : ℝ) :
    Tendsto (fun j => ⨆ t : W.J, (sizeTwo (D.leaf t) (V j t) +
        ENNReal.ofReal c * sizeZ (D.leaf t) (Graph.position (V j t)))) atTop
      (𝓝 (⨆ t : W.J, (sizeTwo (D.leaf t) (v t) +
        ENNReal.ofReal c * sizeZ (D.leaf t) (Graph.position (v t))))) := by
  have hn : graphSize D W Λ + ENNReal.ofReal c * (ENNReal.ofReal (Λ ^ (5/4:ℝ)) *
      ‖Graph.position (η := θ)‖ₑ) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨graphSize_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top)⟩
  refine size_limit (I := Icc W.a W.b) (G := fun t u => sizeTwo (D.leaf t) u +
    ENNReal.ofReal c * sizeZ (D.leaf t) (Graph.position u)) hn (fun t u w => ?_)
    (fun t u => ?_) hV
  · refine (add_le_add (hc.sizeTwo_triangle t u w)
      (mul_le_mul_right (hc.graphZ_triangle t u w) _)).trans_eq ?_
    rw [mul_add]
    exact add_add_add_comm _ _ _ _
  · rw [add_mul,mul_assoc (ENNReal.ofReal c)]
    exact add_le_add (hc.sizeTwo_le t u) (mul_le_mul_right (hc.graphZ_le t u) _)

end Paths

section Sources

namespace Framed

variable (D : Framed S) (W : Window S) {E : Type*} [NormedAddCommGroup E] {u v w : W.J × Space → E}

theorem mixed_triangle (hv : Measurable fun q => ‖v q‖ₑ) (hw : Measurable fun q => ‖w q‖ₑ)
    (h : ∀ q, ‖u q‖ₑ ≤ ‖v q‖ₑ + ‖w q‖ₑ) :
    D.mixed W 1 2 u ≤ D.mixed W 1 2 v + D.mixed W 1 2 w := by
  have h₁ (t : W.J) : D.norm W 2 u t ≤ D.norm W 2 v t + D.norm W 2 w t :=
    seminorm_triangle (hv.comp measurable_prodMk_left) (hw.comp measurable_prodMk_left)
      fun x => h (t,x)
  exact (timeNorm_mono h₁).trans (timeNorm_add (D.norm_measurable W hv ENNReal.ofNat_ne_top)
    (D.norm_measurable W hw ENNReal.ofNat_ne_top) le_rfl)

theorem total_triangle (hv : Measurable fun q => ‖v q‖ₑ) (hw : Measurable fun q => ‖w q‖ₑ)
    (h : ∀ q, ‖u q‖ₑ ≤ ‖v q‖ₑ + ‖w q‖ₑ) :
    D.total W 2 u ≤ D.total W 2 v + D.total W 2 w := seminorm_triangle hv hw h

variable {W}

/-- The length of a field of gradients in the slices. -/
def gradField (P : ℝ × Space → Gradient 3 ℂ) (q : W.J × Space) : ℝ :=
  length (D.form W q.1 q.2) (cov (P (incl q)))

variable {F G : ℝ → HomOne} {P Q : ℝ × Space → Gradient 3 ℂ}

theorem gradField_measurable (hP : Measurable P) :
    Measurable fun q : W.J × Space => ‖D.gradField P q‖ₑ :=
  (length_borel D (hP.comp (incl_measurable W).measurable)).enorm

theorem gradField_triangle (q : W.J × Space) :
    ‖D.gradField P q‖ₑ ≤ ‖D.gradField Q q‖ₑ + ‖D.gradField (P - Q) q‖ₑ := by
  have hn (R : ℝ × Space → Gradient 3 ℂ) : 0 ≤ D.gradField R q := Real.sqrt_nonneg _
  rw [Real.enorm_of_nonneg (hn _),Real.enorm_of_nonneg (hn _),Real.enorm_of_nonneg (hn _),
    ← ENNReal.ofReal_add (hn _) (hn _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have he : cov (P (incl q)) = cov (Q (incl q)) + cov ((P - Q) (incl q)) := by
    rw [← map_add,Pi.sub_apply,add_sub_cancel]
  rw [gradField,he]
  exact (D.form_positive W q.1 q.2).length_add_le _ _

/-- `∫‖dF(t)‖₂dt` is the mixed norm of the length of every joint gradient. -/
theorem homTime_eq (hP : Joint W.a W.b (fun t => (F t).gradient) P) :
    D.homTime W F = D.mixed W 1 2 (D.gradField P : W.J × Space → ℝ) := by
  rw [homTime,← W.lintegral_dt,mixed,timeNorm,eLpNorm_one_eq_lintegral_enorm]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_window W hP.slices] with r hr
  rw [enorm_eq_self,norm,← D.volume_form W r,← D.leaf_eq W r]
  refine eLpNorm_congr_ae (leafVolume_ac.ae_le ?_)
  filter_upwards [hr] with x hx
  rw [gradField]
  change _ = length (D.form W r x) (cov (P (r,x)))
  rw [hx,← D.leaf_eq W r]
  rfl

end Framed

variable (hc : CommonChart D W Λ K ε M η)

theorem hom_difference {F G : HomForcing W.a W.b} {P Q : ℝ × Space → Gradient 3 ℂ}
    (hP : Joint W.a W.b (fun t => (F t).gradient) P)
    (hQ : Joint W.a W.b (fun t => (G t).gradient) Q) :
    Joint W.a W.b (fun t => ((F - G : HomForcing W.a W.b) t).gradient) (P - Q) := by
  refine (hP.sub hQ).congr ?_
  filter_upwards [Lp.coeFn_sub F G] with t ht
  rw [ht,Pi.sub_apply,gradient_sub]
  exact (Lp.coeFn_sub _ _).symm

theorem sum_triangle (F G : SumForcing W.a W.b) :
    D.sumNorm W F ≤ D.sumNorm W G + D.sumNorm W (F - G : SumForcing W.a W.b) := by
  obtain ⟨f,hf⟩ := joint_square (Lp.aestronglyMeasurable F)
  obtain ⟨g,hg⟩ := joint_square (Lp.aestronglyMeasurable G)
  have hd : Joint W.a W.b (fun t => ((F - G : SumForcing W.a W.b) t : Space → ℂ)) (f - g) := by
    refine (hf.sub hg).congr ?_
    filter_upwards [Lp.coeFn_sub F G] with t ht
    rw [ht]
    exact (Lp.coeFn_sub _ _).symm
  rw [D.sumNorm_eq W hf.slices,D.sumNorm_eq W hg.slices,D.sumNorm_eq W hd.slices]
  have hi := (incl_measurable W).measurable
  refine D.mixed_triangle W (hg.measurable.comp hi).enorm
    ((hf.measurable.sub hg.measurable).comp hi).enorm fun q => ?_
  have h := enorm_add_le (g (incl q)) (f (incl q) - g (incl q))
  rwa [add_sub_cancel] at h

theorem hom_triangle (F G : HomForcing W.a W.b) :
    D.homNorm W F ≤ D.homNorm W G + D.homNorm W (F - G : HomForcing W.a W.b) ∧
      D.homTime W F ≤ D.homTime W G + D.homTime W (F - G : HomForcing W.a W.b) := by
  obtain ⟨P,hP⟩ := joint_gradient (Lp.aestronglyMeasurable F)
  obtain ⟨Q,hQ⟩ := joint_gradient (Lp.aestronglyMeasurable G)
  have hd := hom_difference hP hQ
  have h₁ := D.gradField_measurable (W := W) hQ.measurable
  have h₂ := D.gradField_measurable (W := W) hd.measurable
  rw [D.homNorm_eq W hP,D.homNorm_eq W hQ,D.homNorm_eq W hd,D.homTime_eq hP,D.homTime_eq hQ,
    D.homTime_eq hd]
  exact ⟨D.total_triangle W h₁ h₂ fun q => D.gradField_triangle q,
    D.mixed_triangle W h₁ h₂ fun q => D.gradField_triangle q⟩

include hc

/-- The time Cauchy-Schwarz inequality `B_F ≤ √(2|I|) J_F`. -/
theorem CommonChart.time_le (F : HomForcing W.a W.b) :
    D.homTime W F ≤ ENNReal.ofReal √(2 * (W.b - W.a)) * D.homNorm W F := by
  obtain ⟨P,hP⟩ := joint_gradient (Lp.aestronglyMeasurable F)
  have hm := D.gradField_measurable (W := W) hP.measurable
  have hn := D.norm_measurable W hm (p := 2) ENNReal.ofNat_ne_top
  rw [D.homNorm_eq W hP,D.homTime_eq hP]
  have h₁ : D.mixed W 1 2 (D.gradField P : W.J × Space → ℝ) ≤
      D.mixed W 2 2 (D.gradField P : W.J × Space → ℝ) * W.dt univ ^ (1/2:ℝ) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
      hn.aestronglyMeasurable).trans_eq ?_
    norm_num
    rfl
  have h₂ := (D.measure_bounds W hm hc.cut.lapse).2.1
  have hl : 0 ≤ W.b - W.a := (sub_pos.mpr W.lt).le
  calc _ ≤ _ := h₁
    _ ≤ ENNReal.ofReal √2 * D.total W 2 (D.gradField P : W.J × Space → ℝ) *
        W.dt univ ^ (1/2:ℝ) := mul_le_mul_left h₂ _
    _ = _ := by
      rw [W.dt_univ,ENNReal.ofReal_rpow_of_nonneg hl (by norm_num),← Real.sqrt_eq_rpow,
        mul_right_comm,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul zero_le_two]
      rfl

variable {F : ℕ → HomForcing W.a W.b} {F₀ : HomForcing W.a W.b} (l : Tendsto F atTop (𝓝 F₀))
  {G : ℕ → SumForcing W.a W.b} {G₀ : SumForcing W.a W.b} (l' : Tendsto G atTop (𝓝 G₀))

include l' in
theorem CommonChart.sum_limit :
    Tendsto (fun j => D.sumNorm W (G j)) atTop (𝓝 (D.sumNorm W G₀)) :=
  point_limit (G := fun F : SumForcing W.a W.b => D.sumNorm W F) ENNReal.ofReal_ne_top
    sum_triangle (fun F => (hc.forcing_norms.1 F).1) l'

include l in
theorem CommonChart.hom_limit :
    Tendsto (fun j => D.homNorm W (F j)) atTop (𝓝 (D.homNorm W F₀)) ∧
      Tendsto (fun j => D.homTime W (F j)) atTop (𝓝 (D.homTime W F₀)) := by
  refine ⟨point_limit (G := fun F : HomForcing W.a W.b => D.homNorm W F) ENNReal.ofReal_ne_top
    (fun F G => (hom_triangle F G).1) (fun F => (hc.forcing_norms.2.1 F).1) l,
    point_limit (G := fun F : HomForcing W.a W.b => D.homTime W F)
      (c := ENNReal.ofReal √(2 * (W.b - W.a)) * ENNReal.ofReal (Λ ^ (5/4:ℝ)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (fun F G => (hom_triangle F G).2) (fun F => ?_) l⟩
  rw [mul_assoc]
  exact (hc.time_le F).trans (mul_le_mul_right (hc.forcing_norms.2.1 F).1 _)

end Sources
end Curvature.ProductSlab
