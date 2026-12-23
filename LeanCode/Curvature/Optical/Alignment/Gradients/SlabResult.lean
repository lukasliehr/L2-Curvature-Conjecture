import Curvature.Optical.Alignment.Gradients.SlabBound

/-!
# The norms of the cut component gradient on a slab

Lemma `st:fd115-3:gradients` for `S > 0`. In the identity for `ϑ_md_Pw_i` the shear is replaced by
`ϑ_{m+1}C_v`, which has the block norm of the localized shear bound. The connection arrays and the
ordinary fields have block norms at most `Cη`. The cut coefficients are multipliers.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Optical.AngularGeometry
open Optical.NormalData (Event Sign)
open Planar.Bands (Pq comparisonCost realFourier)
open ScreenEnergy (traceFactor traceFactor_pos)
open Sharp (Cutoff)
open Sharp.Frame (ListSpace SlabField Smooth Word)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {Λ S K η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)

/-- The common block bound of the lists in the identity of the component gradient. -/
def listSize (p : Heat.Profiles) (K Λ : ℝ) : ℝ :=
  shearCost p K Λ + traceFactor K 0 1 * K + traceFactor K 0 2 * K + connectionConstant K Λ

/-- The block bound of the cut component gradient for `S > 0`. -/
def slabGradientCost (p : Heat.Profiles) (K Λ : ℝ) : ℝ :=
  gradientCost (coefficientCost K Λ (traceFactor K 0 2)) (listSize p K Λ)

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
  (x₀ : Space) {m : ℕ} {v : planeAt θ} {t : ℝ}

/-- The cut component gradient `ϑ_md_Pw_i` on the face. -/
def cutGradient (m : ℕ) (v : planeAt θ) (i : Fin 3) : SlabField 0 1 := fun z =>
  D.cutoff σ θ c x₀ m z.2 • (D.chart σ θ).planeField c (D.toBackground.compD σ θ v i) z

theorem cutGradient_smooth (m : ℕ) (v : planeAt θ) (i : Fin 3) :
    Smooth S (D.cutGradient σ θ c x₀ m v i) := by
  intro I J
  have hf := planeGradient_smooth (D.chart σ θ) c (D.toBackground.comp_smooth σ θ v i) I J
  have hϑ := ((D.graph_cutoffs_face σ θ c x₀).smooth m).comp (contDiff_snd (E := ℝ) (F := R₂))
  refine (hϑ.contDiffOn.smul hf).congr fun z _ => ?_
  exact congrFun (map_smul (Tensor.components Sharp.Frame.basis 0 1) _ _) (I,J)

theorem cutGradient_list (m : ℕ) (v : planeAt θ) (i : Fin 3) (z : ℝ × R₂) (w : Word 1) :
    ((D.planar σ θ c).A.entries (D.cutGradient σ θ c x₀ m v i) z : ListSpace 1) w =
      D.cutoff σ θ c x₀ m z.2 * D.toBackground.compD σ θ v i ((D.chart σ θ).face c z)
        ![(D.planar σ θ c).screen z (w 0)] := by
  have h : (D.planar σ θ c).A.entries (D.cutGradient σ θ c x₀ m v i) z =
      D.cutoff σ θ c x₀ m z.2 • (D.planar σ θ c).list (D.toBackground.compD σ θ v i) z :=
    map_smul (Sharp.Frame.components ((D.planar σ θ c).A.e z.1 z.2) 0 1) _ _
  rw [h]
  exact congrArg (D.cutoff σ θ c x₀ m z.2 * ·) ((D.planar σ θ c).list_one _ z w)

theorem cutGradient_support (m : ℕ) (v : planeAt θ) (i : Fin 3) (z : ℝ × R₂)
    (hz : z.2 ∉ tsupport (D.cutoff σ θ c x₀ m)) :
    (D.planar σ θ c).A.entries (D.cutGradient σ θ c x₀ m v i) z = 0 := by
  refine PiLp.ext fun w => ?_
  rw [D.cutGradient_list σ θ c x₀ m v i z w,image_eq_zero_of_notMem_tsupport hz,zero_mul]
  rfl

/-! ### The lists -/

include D σ θ c x₀ in
theorem listSize_bounds : shearCost p K Λ ≤ listSize p K Λ ∧
    traceFactor K 0 1 * K ≤ listSize p K Λ ∧ traceFactor K 0 2 * K ≤ listSize p K Λ ∧
      connectionConstant K Λ ≤ listSize p K Λ ∧ 0 ≤ listSize p K Λ := by
  have hK := zero_lt_one.trans_le D.one
  have h₁ : 0 ≤ shearCost p K Λ := mul_nonneg (PlanarTransport.pieceCost_nonneg (mul_nonneg
    (PlanarTransport.coeffCost_nonneg ScreenLists.act) (matrixConstant_nonneg hK)) _)
      (add_nonneg (mul_nonneg (startCost_nonneg hK (D.cutoff_bounds σ θ c x₀ 0 (by norm_num)).1)
        hK.le) (sourceConstant_nonneg p D.one (D.normalConstant_nonneg σ θ c x₀)))
  have h₂ := mul_nonneg (traceFactor_pos hK 0 1).le hK.le
  have h₃ := mul_nonneg (traceFactor_pos hK 0 2).le hK.le
  have h₄ := (arrayConstant_nonneg D.one D.one_ratio).trans (arrayConstant_le D.one D.one_ratio)
  unfold listSize
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

variable (C : Cutoff)

include D in
theorem list_le {a : ℝ} (h : a ≤ listSize p K Λ) :
    ENNReal.ofReal (a*η) ≤ ENNReal.ofReal (listSize p K Λ * η) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h D.range.1)

/-- The ordinary fields with one slot. -/
theorem ordinary_one {F : SlotField 1} (hF : faceE (D.planar σ θ c) F ≤ ENNReal.ofReal (K*η))
    (a : Fin 2) : BlockBound C S (fun z => F ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z a]) (ENNReal.ofReal (listSize p K Λ * η)) := by
  have hK := zero_lt_one.trans_le D.one
  have h := (energy_blocks C (D.planar σ θ c).A hF).1.entry fun _ => a
  refine (h.congr fun t _ y => ((D.planar σ θ c).list_one F (t,y) fun _ => a).symm).mono ?_
  rw [← ENNReal.ofReal_mul (traceFactor_pos hK 0 1).le,← mul_assoc]
  exact D.list_le (D.listSize_bounds σ θ c 0).2.1

/-- The ordinary fields with two slots. -/
theorem ordinary_two {F : SlotField 2} (hF : faceE (D.planar σ θ c) F ≤ ENNReal.ofReal (K*η))
    (a b : Fin 2) : BlockBound C S (fun z => F ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z a,(D.planar σ θ c).screen z b])
        (ENNReal.ofReal (listSize p K Λ * η)) := by
  have hK := zero_lt_one.trans_le D.one
  have h := (energy_blocks C (D.planar σ θ c).A hF).1.entry ![a,b]
  refine (h.congr fun t _ y => ((D.planar σ θ c).list_two F (t,y) ![a,b]).symm).mono ?_
  rw [← ENNReal.ofReal_mul (traceFactor_pos hK 0 2).le,← mul_assoc]
  exact D.list_le (D.listSize_bounds σ θ c 0).2.2.1

/-- The entries of the connection arrays. -/
theorem array_blocks (I : Fin 3 × Fin 3 × Fin 3) : BlockBound C S (fun z =>
    D.toBackground.array ((D.chart σ θ).face c z) I) (ENNReal.ofReal (listSize p K Λ * η)) := by
  have h := (D.connections σ θ c 0 C).1 I.1
  have hb : BlockBound C S (D.pull σ θ c fun J : Fin 3 × Fin 3 => spatialArray D.toFields (I.1,J))
      (ENNReal.ofReal (connectionConstant K Λ * η)) :=
    ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => (h.slice t ht).1,h.block⟩
  exact (hb.entry I.2).mono (D.list_le (D.listSize_bounds σ θ c 0).2.2.2.1)

variable (hv : ‖v‖ = 1)
include hv

/-- The cut shear. -/
theorem shear_blocks (hm : m ≤ 3) (a b : Fin 2) : BlockBound C S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.shear σ θ v ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z a,(D.planar σ θ c).screen z b])
        (ENNReal.ofReal (listSize p K Λ * η)) := by
  have hb : BlockBound C S (D.cutList σ θ c x₀ m v) (ENNReal.ofReal (shearCost p K Λ * η)) :=
    ⟨(ae_restrict_mem measurableSet_Icc).mono fun t ht => D.cutList_two σ θ c x₀ m v t ht,
      D.cutList_blocks σ θ c x₀ hv hm C⟩
  refine ((hb.entry ![a,b]).congr fun t _ y => ?_).mono
    (D.list_le (D.listSize_bounds σ θ c x₀).1)
  rw [D.cutList_eq]
  exact (congrArg (D.cutoff σ θ c x₀ m y * ·)
    ((D.planar σ θ c).list_two (D.toBackground.shear σ θ v) (t,y) ![a,b])).symm

/-! ### The component gradient -/

/-- One entry of the cut component gradient. -/
theorem gradient_row (hm : m ≤ 2) (i : Fin 3) (a : Fin 2) : BlockBound C S (fun z =>
    D.cutoff σ θ c x₀ m z.2 * D.toBackground.compD σ θ v i ((D.chart σ θ).face c z)
      ![(D.planar σ θ c).screen z a])
        (18 * (ENNReal.ofReal (rowFactor (coefficientCost K Λ (traceFactor K 0 2))) *
          ENNReal.ofReal (listSize p K Λ * η))) := by
  have hm₀ : m ≤ 3 := hm.trans (by norm_num)
  have hm₁ : m + 1 ≤ 3 := Nat.succ_le_succ hm
  obtain ⟨r₁,r₂,r₃,r₄,-⟩ := D.rows σ θ c
  refine row_blocks
    (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m hm₀).1).1
    (D.comp_coefficient σ θ c x₀ hm₀ hv i) (D.unit_coefficient σ θ c x₀ hm₀ C i)
    (D.angular_coefficient σ θ c x₀ hm₁ hv a) (D.frame_coefficient σ θ c x₀ hm₀ C i)
    (D.angular_coefficient σ θ c x₀ hm₁ hv) (fun j => D.frame_coefficient σ θ c x₀ hm₁ C j a)
    (D.comp_coefficient σ θ c x₀ hm₀ hv) (D.ordinary_one σ θ c C (le_self_add.trans r₃) a)
    (D.shear_blocks σ θ c x₀ C hv hm₁ a) (D.ordinary_one σ θ c C r₂)
    (D.ordinary_two σ θ c C r₁ a) (D.ordinary_two σ θ c C r₄ a)
    (fun j l => D.array_blocks σ θ c C (j,l,i)) fun t ht y => ?_
  have hn : D.cutoff σ θ c x₀ m y * D.cutoff σ θ c x₀ (m+1) y = D.cutoff σ θ c x₀ m y := by
    by_cases hy : y ∈ tsupport (D.cutoff σ θ c x₀ m)
    · rw [(D.graph_cutoffs_face σ θ c x₀).nested m y hy,mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_mul]
  let P := (D.chart σ θ).face c (t,y)
  let e := (D.planar σ θ c).screen (t,y)
  have he := D.toBackground.component_frame σ θ v (p := P) ht
    ((D.planar σ θ c).screen_frame (z := (t,y)) ht) i a
  refine (congrArg (D.cutoff σ θ c x₀ m y * ·) he).trans (cut_row hn _ _ _ _ _ _ _ _ _ _
    (fun j => D.toBackground.flatFrame σ θ j P ![e a]) (fun l => D.toBackground.comp σ θ v l P)
      fun j l => D.toBackground.array P (j,l,i))

/-- The block bound of the component list, `𝒳_∞((ϑ_md_Pw_i)_e) ≤ Cη`. -/
theorem gradient_blocks (hm : m ≤ 2) (i : Fin 3) : realFourier C ⊤ S
    ((D.planar σ θ c).A.entries (D.cutGradient σ θ c x₀ m v i)) ≤
      ENNReal.ofReal (slabGradientCost p K Λ * η) := by
  have hk := (coefficient_sizes D.one D.traceFactor_nonneg (D.cutoff_bounds σ θ c x₀ m
    (hm.trans (by norm_num))).1).1
  exact (gradient_entries hk (f := (D.planar σ θ c).A.entries (D.cutGradient σ θ c x₀ m v i))
    fun a => (D.gradient_row σ θ c x₀ C hv hm i a).congr fun t _ y =>
      D.cutGradient_list σ θ c x₀ m v i (t,y) fun _ => a).blocks

include C in
/-- The planar norm and the Besov norm on every leaf. -/
theorem gradient_bounds (hm : m ≤ 2) (i : Fin 3) :
    Pq p ⊤ ((D.planar σ θ c).A.toSlab (D.planar σ θ c).coordinates.density)
      (D.cutGradient σ θ c x₀ m v i) ≤
        ENNReal.ofReal (comparisonCost K (0+1) p * (slabGradientCost p K Λ * η)) ∧
    ∀ (t : ℝ) (ht : t ∈ Icc 0 S), leafBesov p ((D.planar σ θ c).A.leaf t ht)
      (fun y => D.cutGradient σ θ c x₀ m v i (t,y)) ≤
        ENNReal.ofReal (comparisonCost K (0+1) p * (slabGradientCost p K Λ * η)) := by
  rw [ENNReal.ofReal_mul (zero_le_one.trans (Planar.Bands.comparisonCost_ge_one p D.one (0+1)))]
  exact compact_field_bounds C p (D.planar σ θ c).A D.T.pos D.one
    (D.planar σ θ c).coordinates.density (D.cutGradient_smooth σ θ c x₀ m v i)
      ((D.graph_cutoffs_face σ θ c x₀).compact m) (D.cutGradient_support σ θ c x₀ m v i)
        (D.gradient_blocks σ θ c x₀ C hv hm i)

end SlabData
end Curvature.Optical.Alignment
