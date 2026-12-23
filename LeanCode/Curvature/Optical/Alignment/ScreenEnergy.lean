import Curvature.Optical.Alignment.Cap
import Curvature.Optical.Alignment.Data
import Curvature.Optical.Bootstrap.Fourier
import Curvature.Optical.Massive.EnergyProduct.Components
import Curvature.Optical.Massive.Sobolev.Orders
import Curvature.Optical.Planar.Cap.Static
import Curvature.Optical.Planar.Components

/-!
# Energy and products in parallel components

Lemma `st:fd115-3:energy`. The component list of a screen field of finite energy `E(F)` has a
continuous half-order representative, whose norms, `L⁴` norms and Fourier blocks are bounded by
`E(F)`. Products of two lists are of order one quarter in space, hence their square integrated
blocks are summable. For `S = 0` the same static bounds hold on the slice.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.Alignment.ScreenEnergy

open Bootstrap.Blocks (fixed uniform)
open Fourier.ProductL2 (slice)
open Massive (Xq)
open Massive.Arrays (bulkCost one_le_bulkCost)
open Massive.EnergyProduct (flatCost flatCost_pos traceCost_pos)
open Massive.EnergySpace (path path_continuous path_physical trace_bound traceCost)
open Planar (Geometry componentCost componentCost_pos)
open Planar.Bands (fixedRealFourier measurable_realFourier realFourier)
open Sharp (Cutoff RealEnergy slab time)
open Sharp.Euclidean (energy realSize slice_congr)
open Sharp.Frame (Leaf ListSpace Smooth SlabField frameFactor frameFactor_pos)
open Sobolev (Hs L2Class)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S K : ℝ} {p q r l : ℕ}

section Lists
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (C : Cutoff) {f : ℝ × R₂ → V}

/-- On an interval of length S the square integrated blocks are at most `√S` times the uniform
ones. -/
theorem blocks_two_le (hS : 0 ≤ S) (hf : AEStronglyMeasurable f (slab S)) :
    realFourier C 2 S f ≤ ENNReal.ofReal (√S) * realFourier C ⊤ S f := by
  rw [realFourier,realFourier,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => ?_
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top
    (measurable_realFourier C hf j)
  rw [Sharp.time_mass,ENNReal.toReal_top,div_zero,sub_zero,ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg hS (by norm_num),← Real.sqrt_eq_rpow] at h
  exact h.trans_eq (mul_comm _ _)

/-- For `S = 0` the square integrated blocks vanish. -/
theorem blocks_zero (f : ℝ × R₂ → V) : realFourier C 2 0 f = 0 :=
  (Bootstrap.Blocks.singleton C 0 le_rfl).1

/-- The uniform blocks of a list of finite energy. -/
theorem blocks_top_le (u : RealEnergy S V) (he : f =ᵐ[slab S] u.v) : realFourier C ⊤ S f ≤
    ENNReal.ofReal (bulkCost (1/2)) * (ENNReal.ofReal traceCost * u.size) := by
  refine uniform C ?_
  filter_upwards [u.value_ae,slice_congr he,ae_restrict_mem measurableSet_Icc] with t h₁ h₂ ht
  rw [h₂,← h₁]
  exact le_self_add.trans (trace_bound C u ht)

/-- The planar `L⁴` bound of a half-order slice. -/
theorem slice_four (v : L2Class 2 V) : eLpNorm v 4 volume ≤
    ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) * realSize (1/2) v := by
  have hc := Sharp.PlaneSobolev.C_pos (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  by_cases h : realSize (1/2) v < ⊤
  · obtain ⟨w,rfl⟩ := (Massive.Sums.size_finite_iff (by norm_num) v).mp h
    rw [Sharp.Euclidean.realSize_physical]
    exact Sharp.PlaneSobolev.real_four w
  · rw [not_lt_top_iff.mp h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
    exact le_top

/-- The square integrated blocks of a product of two lists of finite energy. -/
theorem product_two_le {W E : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hS : 0 < S) (b : V →L[ℝ] W →L[ℝ] E) {g : ℝ × R₂ → W} (hf : energy S f < ⊤)
    (hg : energy S g < ⊤) : MemLp (fun z => b (f z) (g z)) 2 (slab S) ∧
      realFourier C 2 S (fun z => b (f z) (g z)) ≤
        ENNReal.ofReal (flatCost (finrank ℝ V) (finrank ℝ W)) * ‖b‖ₑ * energy S f *
          energy S g := by
  obtain ⟨d⟩ := (Massive.EnergySpace.components_iff hS).mp
    ((Sharp.Euclidean.energy_finite_iff f).mp hf)
  obtain ⟨e⟩ := (Massive.EnergySpace.components_iff hS).mp
    ((Sharp.Euclidean.energy_finite_iff g).mp hg)
  obtain ⟨hm,hb⟩ := Massive.EnergyProduct.components C b hS d e.mem.1 e.spatial
  refine ⟨hm,?_⟩
  rw [← Massive.EnergyProduct.fourier_eq C hm]
  refine (le_add_self.trans hb).trans (mul_le_mul_right ?_ _)
  exact (le_self_add.trans le_self_add).trans (e.energy_bounds hS).1

end Lists

section Slab

/-- The constant of the traces and uniform blocks. -/
def traceFactor (K : ℝ) (p q : ℕ) : ℝ :=
  (traceCost + bulkCost (1/2) * traceCost + traceCost) * componentCost K p q

/-- The constant of the products. -/
def productFactor (K : ℝ) (p q r l : ℕ) (B : ℝ) : ℝ :=
  flatCost (finrank ℝ (ListSpace (p+q))) (finrank ℝ (ListSpace (r+l))) * B *
    componentCost K p q * componentCost K r l

theorem traceFactor_pos (hK : 0 < K) (p q : ℕ) : 0 < traceFactor K p q := by
  have h₁ := traceCost_pos
  have h₂ := one_le_bulkCost (by norm_num : (0:ℝ) < 1/2)
  have h₃ := componentCost_pos hK p q
  unfold traceFactor
  positivity

theorem productFactor_nonneg (hK : 0 < K) (p q r l : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ productFactor K p q r l B := by
  have h₁ := (flatCost_pos (finrank ℝ (ListSpace (p+q))) (finrank ℝ (ListSpace (r+l)))).le
  have h₂ := (componentCost_pos hK p q).le
  have h₃ := (componentCost_pos hK r l).le
  unfold productFactor
  positivity

variable (C : Cutoff) (A : Geometry K S)

/-- The continuous half-order representative of a component list of finite energy, with the
bounds of its traces and blocks. -/
theorem slab_traces {F : SlabField p q} (hF : A.energy F < ⊤) :
    ∃ U : ℝ → Hs.realSpace (1/2) 2 (ListSpace (p+q)), ContinuousOn U (Icc 0 S) ∧
      (∀ᵐ t ∂time S, ⇑(Hs.realPhysical (by norm_num) (U t)) =ᵐ[volume]
        fun y => A.entries F (t,y)) ∧
      (Smooth S F → ∀ t ∈ Icc 0 S, ⇑(Hs.realPhysical (by norm_num) (U t)) =ᵐ[volume]
        fun y => A.entries F (t,y)) ∧
      (⨆ t ∈ Icc 0 S, ‖U t‖ₑ) + realFourier C ⊤ S (A.entries F) +
        (⨆ t ∈ Icc 0 S, eLpNorm (Hs.realPhysical (by norm_num) (U t)) 4 volume) ≤
          ENNReal.ofReal (traceFactor K p q) * A.energy F := by
  obtain ⟨u⟩ : Nonempty (A.Bulk F) := by
    by_contra h
    rw [A.energy_outside h] at hF
    exact lt_irrefl _ hF
  obtain ⟨w,hv,-,-,he,hw⟩ := u.components
  have hK := (A.P 0).pos
  have hb := one_le_bulkCost (by norm_num : (0:ℝ) < 1/2)
  have ht := traceCost_pos
  have hp (t : ℝ) (h : t ∈ Icc 0 S) : Hs.realPhysical (by norm_num) (path C w t) = u.value t :=
    (path_physical C w h).trans (he h)
  refine ⟨path C w,path_continuous C w,?_,fun hf t h => ?_,?_⟩
  · filter_upwards [u.value_joint,ae_restrict_mem measurableSet_Icc] with t h₁ h
    rw [hp t h]
    exact h₁
  · rw [hp t h]
    exact u.value_classical hf h
  · have hc : ENNReal.ofReal (traceFactor K p q) * A.energy F =
        ENNReal.ofReal traceCost * (ENNReal.ofReal (componentCost K p q) * u.size) +
          ENNReal.ofReal (bulkCost (1/2)) * (ENNReal.ofReal traceCost *
            (ENNReal.ofReal (componentCost K p q) * u.size)) +
          ENNReal.ofReal traceCost * (ENNReal.ofReal (componentCost K p q) * u.size) := by
      rw [A.energy_of_bulk u,traceFactor,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_add (by positivity) ht.le,ENNReal.ofReal_add ht.le (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      ring
    rw [hc]
    refine add_le_add (add_le_add (iSup₂_le fun t h => ?_) ?_) (iSup₂_le fun t h => ?_)
    · rw [← Sharp.Euclidean.realSize_physical (by norm_num) (path C w t),path_physical C w h]
      exact (le_self_add.trans (trace_bound C w h)).trans (mul_le_mul_right hw _)
    · exact (blocks_top_le C w hv).trans (mul_le_mul_right (mul_le_mul_right hw _) _)
    · rw [path_physical C w h]
      exact (le_add_self.trans (trace_bound C w h)).trans (mul_le_mul_right hw _)

/-- Products of two component lists of finite energy. -/
theorem slab_products {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : ListSpace (p+q) →L[ℝ] ListSpace (r+l) →L[ℝ] E)
    {F : SlabField p q} {G : SlabField r l} (hF : A.energy F < ⊤) (hG : A.energy G < ⊤) :
    MemLp (fun z => b (A.entries F z) (A.entries G z)) 2 (slab S) ∧
      realFourier C 2 S (fun z => b (A.entries F z) (A.entries G z)) ≤
        ENNReal.ofReal (productFactor K p q r l ‖b‖) * A.energy F * A.energy G := by
  have h₁ := A.component_energy F
  have h₂ := A.component_energy G
  have hK := (A.P 0).pos
  obtain ⟨hm,hb⟩ := product_two_le C A.time.1 b
    (h₁.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF))
    (h₂.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG))
  refine ⟨hm,hb.trans ((mul_le_mul' (mul_le_mul_right h₁ _) h₂).trans_eq ?_)⟩
  have h₃ := (flatCost_pos (finrank ℝ (ListSpace (p+q))) (finrank ℝ (ListSpace (r+l)))).le
  have h₄ := (componentCost_pos hK p q).le
  have h₅ : ENNReal.ofReal ‖b‖ = ‖b‖ₑ := ofReal_norm b
  rw [productFactor,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul h₃,h₅]
  ring

end Slab

section Cap

/-- The constant of the static bounds. -/
def capFactor (K : ℝ) (r : ℕ) : ℝ :=
  (1 + bulkCost (1/2) + Sharp.PlaneSobolev.C (1/2)) * frameFactor K r (1/2)

variable (C : Cutoff) (L : Leaf K)

/-- A component list of finite half-order size on a leaf is square integrable for `dy`. -/
theorem leaf_mem {F : R₂ → Tensor R₂ p q} {s : ℝ} (hF : Planar.fractional L s F < ⊤) :
    MemLp (L.list F) 2 L.P.μ ∧ MemLp (L.list F) 2 volume := by
  have h : MemLp (L.list F) 2 L.P.μ := by
    by_contra h
    rw [Planar.fractional_outside L s F h] at hF
    exact lt_irrefl _ hF
  exact ⟨h,h.1.mono_ac L.P.volume_ac,(Sharp.Frame.leaf_two L.P (L.list F)).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2)⟩

/-- The half-order size of the list for `dy` and the size on the leaf. -/
theorem half_list_le {F : R₂ → Tensor R₂ p q} (hF : Planar.fractional L (1/2) F < ⊤)
    (h : MemLp (L.list F) 2 volume) : realSize (1/2) (h.toLp (L.list F)) ≤
      ENNReal.ofReal (frameFactor K (p+q) (1/2)) * Planar.fractional L (1/2) F := by
  obtain ⟨hm,-⟩ := leaf_mem L hF
  have h₁ := L.fractional_read (p+q) (s := 1/2) ⟨by norm_num,by norm_num⟩ (hm.toLp (L.list F))
  have h₂ : L.read (p+q) (hm.toLp (L.list F)) = h.toLp (L.list F) := by
    refine Lp.ext ((L.read_ae (p+q) (hm.toLp (L.list F))).trans ?_)
    exact (L.P.volume_ac.ae_eq hm.coeFn_toLp).trans h.coeFn_toLp.symm
  rw [h₂] at h₁
  refine h₁.trans_eq ?_
  rw [Planar.fractional,dif_pos hm]

/-- The `L⁴` bound of a component list on a leaf. -/
theorem four_list_le {F : R₂ → Tensor R₂ p q} (hF : Planar.fractional L (1/2) F < ⊤) :
    eLpNorm (L.list F) 4 volume ≤ ENNReal.ofReal (Sharp.PlaneSobolev.C (1/2)) *
      (ENNReal.ofReal (frameFactor K (p+q) (1/2)) * Planar.fractional L (1/2) F) := by
  have h := (leaf_mem L hF).2
  exact ((eLpNorm_congr_ae h.coeFn_toLp).symm.trans_le (slice_four (h.toLp (L.list F)))).trans
    (mul_le_mul_right (half_list_le L hF h) _)

/-- The static bounds of a component list on a leaf. -/
theorem cap_traces {F : R₂ → Tensor R₂ p q} (hF : Planar.fractional L (1/2) F < ⊤) :
    ∃ h : MemLp (L.list F) 2 volume, realSize (1/2) (h.toLp (L.list F)) +
      fixedRealFourier C (h.toLp (L.list F)) + eLpNorm (L.list F) 4 volume ≤
        ENNReal.ofReal (capFactor K (p+q)) * Planar.fractional L (1/2) F := by
  have h := (leaf_mem L hF).2
  have h₁ := half_list_le L hF h
  have h₂ := one_le_bulkCost (by norm_num : (0:ℝ) < 1/2)
  have h₃ := Sharp.PlaneSobolev.C_pos (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  refine ⟨h,(add_le_add (add_le_add h₁ (fixed C h₁)) (four_list_le L hF)).trans_eq ?_⟩
  rw [capFactor,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) h₃.le,
    ENNReal.ofReal_add zero_le_one (by positivity),ENNReal.ofReal_one]
  ring

/-- Products of two component lists on a leaf are square integrable. -/
theorem cap_products {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ListSpace (p+q) →L[ℝ] ListSpace (r+l) →L[ℝ] E) {F : R₂ → Tensor R₂ p q}
    {G : R₂ → Tensor R₂ r l} (hF : Planar.fractional L (1/2) F < ⊤)
    (hG : Planar.fractional L (1/2) G < ⊤) :
    MemLp (fun y => b (L.list F y) (L.list G y)) 2 volume := by
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have h₁ : MemLp (L.list F) 4 volume := ⟨(leaf_mem L hF).2.1,(four_list_le L hF).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF))⟩
  have h₂ : MemLp (L.list G) 4 volume := ⟨(leaf_mem L hG).2.1,(four_list_le L hG).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG))⟩
  exact MemLp.of_bilin (fun u v => b u v) ‖b‖₊ h₁ h₂
    (b.aestronglyMeasurable_comp₂ h₁.1 h₂.1) (.of_forall fun y => b.le_opNorm₂ _ _)

theorem capFactor_pos (hK : 0 < K) (r : ℕ) : 0 < capFactor K r := by
  have h₂ := one_le_bulkCost (by norm_num : (0:ℝ) < 1/2)
  have h₃ := Sharp.PlaneSobolev.C_pos (show (1/2:ℝ) ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
  have h₄ := frameFactor_pos hK r (s := 1/2) ⟨by norm_num,by norm_num⟩
  unfold capFactor
  positivity

end Cap

end Curvature.Optical.Alignment.ScreenEnergy

namespace Curvature.Optical.Alignment

open Angular (Sphere)
open Optical.NormalData (Sign)
open Planar.Bands (fixedRealFourier realFourier)
open ScreenEnergy
open Sharp (Cutoff slab time)
open Sharp.Euclidean (energy realSize)
open Sharp.Frame (ListSpace Smooth SlabField)
open Sobolev (Hs)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

/-- Lemma `st:fd115-3:energy`. The constant depends on K, the cutoff, the tensor types and the
bilinear map. For `S > 0` the suprema are taken over the continuous representative U in
`H^{1/2}`, and for `S = 0` over the given slice, where the square integrated blocks vanish. -/
theorem energy_products (C : Cutoff) {K : ℝ} (hK : 1 ≤ K) (p q r l : ℕ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : ListSpace (p+q) →L[ℝ] ListSpace (r+l) →L[ℝ] E) : ∃ M : ℝ, 0 < M ∧
    (∀ {P : Heat.Profiles} {Λ S η : ℝ} (D : SlabData P K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ)
      (F : SlabField p q), (D.planar σ θ c).A.energy F < ⊤ →
      energy S ((D.planar σ θ c).A.entries F) ≤
        ENNReal.ofReal M * (D.planar σ θ c).A.energy F ∧
      (∃ U : ℝ → Hs.realSpace (1/2) 2 (ListSpace (p+q)), ContinuousOn U (Icc 0 S) ∧
        (∀ᵐ t ∂time S, ⇑(Hs.realPhysical (by norm_num) (U t)) =ᵐ[volume]
          fun y => (D.planar σ θ c).A.entries F (t,y)) ∧
        (Smooth S F → ∀ t ∈ Icc 0 S, ⇑(Hs.realPhysical (by norm_num) (U t)) =ᵐ[volume]
          fun y => (D.planar σ θ c).A.entries F (t,y)) ∧
        (⨆ t ∈ Icc 0 S, ‖U t‖ₑ) + realFourier C ⊤ S ((D.planar σ θ c).A.entries F) +
          (⨆ t ∈ Icc 0 S, eLpNorm (Hs.realPhysical (by norm_num) (U t)) 4 volume) ≤
            ENNReal.ofReal M * (D.planar σ θ c).A.energy F) ∧
      realFourier C 2 S ((D.planar σ θ c).A.entries F) ≤
        ENNReal.ofReal (√S) * realFourier C ⊤ S ((D.planar σ θ c).A.entries F) ∧
      ∀ G : SlabField r l, (D.planar σ θ c).A.energy G < ⊤ →
        MemLp (fun z => b ((D.planar σ θ c).A.entries F z) ((D.planar σ θ c).A.entries G z)) 2
          (slab S) ∧
        realFourier C 2 S
          (fun z => b ((D.planar σ θ c).A.entries F z) ((D.planar σ θ c).A.entries G z)) ≤
            ENNReal.ofReal M * (D.planar σ θ c).A.energy F * (D.planar σ θ c).A.energy G) ∧
    ∀ {Λ η : ℝ} (D : CapData K Λ η) (σ : Sign) (θ : Sphere) (c : ℝ) (F : R₂ → Tensor R₂ p q),
      Planar.fractional (D.leaf σ θ c) (1/2) F < ⊤ →
      (∃ h : MemLp ((D.leaf σ θ c).list F) 2 volume,
        realSize (1/2) (h.toLp ((D.leaf σ θ c).list F)) +
          fixedRealFourier C (h.toLp ((D.leaf σ θ c).list F)) +
            eLpNorm ((D.leaf σ θ c).list F) 4 volume ≤
              ENNReal.ofReal M * Planar.fractional (D.leaf σ θ c) (1/2) F) ∧
      (∀ u : ℝ × R₂ → ListSpace (p+q), realFourier C 2 0 u = 0) ∧
      ∀ G : R₂ → Tensor R₂ r l, Planar.fractional (D.leaf σ θ c) (1/2) G < ⊤ →
        MemLp (fun y => b ((D.leaf σ θ c).list F y) ((D.leaf σ θ c).list G y)) 2 volume ∧
        ∀ u : ℝ × R₂ → E, realFourier C 2 0 u = 0 := by
  have hK₀ := zero_lt_one.trans_le hK
  have h₁ := Planar.componentCost_pos hK₀ p q
  have h₂ := traceFactor_pos hK₀ p q
  have h₃ := productFactor_nonneg hK₀ p q r l (norm_nonneg b)
  have h₄ := capFactor_pos hK₀ (p+q)
  let M := Planar.componentCost K p q + traceFactor K p q + productFactor K p q r l ‖b‖ +
    capFactor K (p+q)
  have m₁ : Planar.componentCost K p q ≤ M := by linarith
  have m₂ : traceFactor K p q ≤ M := by linarith
  have m₃ : productFactor K p q r l ‖b‖ ≤ M := by linarith
  have m₄ : capFactor K (p+q) ≤ M := by linarith
  refine ⟨M,by positivity,fun D σ θ c F hF => ⟨?_,?_,?_,fun G hG => ?_⟩,
    fun D σ θ c F hF => ⟨?_,blocks_zero C,fun G hG => ⟨cap_products _ b hF hG,blocks_zero C⟩⟩⟩
  · exact ((D.planar σ θ c).A.component_energy F).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal m₁) _)
  · obtain ⟨U,h₅,h₆,h₇,h₈⟩ := slab_traces C (D.planar σ θ c).A hF
    exact ⟨U,h₅,h₆,h₇,h₈.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m₂) _)⟩
  · obtain ⟨u,hu⟩ := (D.planar σ θ c).A.components_inEnergy hF
    exact blocks_two_le C (D.planar σ θ c).A.time.1.le (u.v_mem.1.congr hu.symm)
  · obtain ⟨h₅,h₆⟩ := slab_products C (D.planar σ θ c).A b hF hG
    exact ⟨h₅,h₆.trans (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal m₃) _) _)⟩
  · obtain ⟨h₅,h₆⟩ := cap_traces C (D.leaf σ θ c) hF
    exact ⟨h₅,h₆.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal m₄) _)⟩

end Curvature.Optical.Alignment
