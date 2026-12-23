import Curvature.Strategy.CapSpaces.Basic

/-!
# The cap spaces and their seminorms

Part 7, `st:fd039-1:cap-spaces`. The first and the graph space on a leaf are submodules of the pairs
of a.e. classes, for real and complex scalars. The sizes of the label are finite, subadditive and
homogeneous on them, so they define seminorms. A real linear map of the values acts on both spaces
and is bounded by its norm.
-/

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Sobolev (Domain axis HasWeakDeriv)
open Restart.Completed

local notation "X" => Domain 3

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {G : LeafMetric}

section Pairs

/-- Pairs of a.e. classes of measurable functions on `ℝ³`. -/
abbrev Pair (𝕜 : Type*) [RCLike 𝕜] := (X →ₘ[volume] 𝕜) × (X →ₘ[volume] 𝕜)

theorem comp_add (T : 𝕜 →L[ℝ] 𝕜') (f g : X →ₘ[volume] 𝕜) :
    AEEqFun.comp T T.continuous (f + g) =
      AEEqFun.comp T T.continuous f + AEEqFun.comp T T.continuous g := by
  refine AEEqFun.ext ?_
  filter_upwards [AEEqFun.coeFn_comp T T.continuous (f + g),AEEqFun.coeFn_comp T T.continuous f,
    AEEqFun.coeFn_comp T T.continuous g,AEEqFun.coeFn_add f g,AEEqFun.coeFn_add
      (AEEqFun.comp T T.continuous f) (AEEqFun.comp T T.continuous g)] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅,Pi.add_apply,h₂,h₃,Function.comp_apply,h₄,Pi.add_apply,map_add]
  rfl

/-- A real linear map of the values acts on pairs. -/
def Pair.map (T : 𝕜 →L[ℝ] 𝕜') : Pair 𝕜 →+ Pair 𝕜' :=
  AddMonoidHom.mk' (fun u => (AEEqFun.comp T T.continuous u.1,AEEqFun.comp T T.continuous u.2))
    fun _ _ => Prod.ext (comp_add T _ _) (comp_add T _ _)

theorem Pair.map_fst (T : 𝕜 →L[ℝ] 𝕜') (u : Pair 𝕜) : (Pair.map T u).1 =ᵐ[volume] T ∘ u.1 :=
  AEEqFun.coeFn_comp T T.continuous u.1

theorem Pair.map_snd (T : 𝕜 →L[ℝ] 𝕜') (u : Pair 𝕜) : (Pair.map T u).2 =ᵐ[volume] T ∘ u.2 :=
  AEEqFun.coeFn_comp T T.continuous u.2

/-- Scalar multiples come from the multiplication of the values. -/
theorem Pair.smul_eq (c : 𝕜) (u : Pair 𝕜) : c • u = Pair.map (ContinuousLinearMap.mul ℝ 𝕜 c) u := by
  have h (f : X →ₘ[volume] 𝕜) : c • f = AEEqFun.comp (ContinuousLinearMap.mul ℝ 𝕜 c)
      (ContinuousLinearMap.mul ℝ 𝕜 c).continuous f := by
    refine AEEqFun.ext ?_
    filter_upwards [AEEqFun.coeFn_smul c f,AEEqFun.coeFn_comp (ContinuousLinearMap.mul ℝ 𝕜 c)
      (ContinuousLinearMap.mul ℝ 𝕜 c).continuous f] with x h₁ h₂
    rw [h₁,h₂]
    rfl
  exact Prod.ext (h u.1) (h u.2)

/-- The size `‖dv‖_{L²(dμ)} + ‖w‖_{L²(dμ)}`. -/
def firstSize (G : LeafMetric) (u : Pair 𝕜) : ℝ≥0∞ :=
  size₁ G (differential u.1) + eLpNorm u.2 2 G.measure

/-- The size `‖∇²v‖_{L²(dμ)} + ‖dw‖_{L²(dμ)} + η‖dv‖_{L²(dμ)}`. -/
def graphSize (η : ℝ) (G : LeafMetric) (u : Pair 𝕜) : ℝ≥0∞ :=
  size₂ G (hessian G u.1) + size₁ G (differential u.2) +
    ENNReal.ofReal η * size₁ G (differential u.1)

/-- The pairs with `v ∈ L⁶(dμ)`, `w ∈ L²(dμ)` and `dv ∈ L²(dμ)`. -/
def IsFirstPair (G : LeafMetric) (u : Pair 𝕜) : Prop := IsFirst G u.1 ∧ MemLp u.2 2 G.measure

/-- The pairs with `v,w ∈ L⁶(dμ)` and `dv,dw,∇²v ∈ L²(dμ)`. -/
def IsGraphPair (G : LeafMetric) (u : Pair 𝕜) : Prop :=
  IsFirst G u.1 ∧ IsFirst G u.2 ∧ IsSecond G u.1

theorem size₁_zero : size₁ G (0 : X → X →L[ℝ] 𝕜) = 0 := by
  have h (x : X) : length (G.form x) (0 : X →L[ℝ] 𝕜) = 0 :=
    (G.positive x).length_eq_zero _ |>.mpr rfl
  simp only [size₁,Pi.zero_apply,h]
  exact eLpNorm_zero

theorem size₂_zero : size₂ G (0 : X → X →L[ℝ] X →L[ℝ] 𝕜) = 0 := by
  have h := size₂_mono (G := G) (A := (0 : X → X →L[ℝ] X →L[ℝ] 𝕜))
    (C := (0 : X → X →L[ℝ] X →L[ℝ] 𝕜)) le_rfl (k := 0) fun x u u' => by simp
  simpa using h

theorem isFirst_zero : IsFirst G (0 : X → 𝕜) where
  six := MemLp.zero
  weak := ⟨_,.zero⟩
  square := by
    rw [size₁_congr HasDifferential.zero.eq,size₁_zero]
    exact ENNReal.zero_lt_top

theorem HasHessian.zero : HasHessian G (0 : X → X →L[ℝ] 𝕜) 0 := fun i _ =>
  weak_congr (HasDifferential.zero (𝕜 := 𝕜) i) .rfl (.of_forall fun _ => (add_zero (0:𝕜)).symm)

theorem isSecond_zero : IsSecond G (0 : X → 𝕜) where
  weak := ⟨_,(HasHessian.eq .zero .zero).1⟩
  square := by
    rw [size₂_congr (HasHessian.eq (G := G) .zero .zero).2,size₂_zero]
    exact ENNReal.zero_lt_top

variable {u w : Pair 𝕜}

theorem IsFirstPair.add (hu : IsFirstPair G u) (hw : IsFirstPair G w) :
    IsFirstPair G (u + w) ∧ firstSize G (u + w) ≤ firstSize G u + firstSize G w := by
  have h₁ := AEEqFun.coeFn_add u.1 w.1
  have h₂ : ((u.2 + w.2 : X →ₘ[volume] 𝕜) : X → 𝕜) =ᵐ[G.measure] u.2 + w.2 :=
    G.measure_ac.ae_le (AEEqFun.coeFn_add u.2 w.2)
  refine ⟨⟨(hu.1.add hw.1).congr h₁.symm,(hu.2.add hw.2).ae_eq h₂.symm⟩,?_⟩
  rw [firstSize,Prod.fst_add,Prod.snd_add,differential_congr h₁,eLpNorm_congr_ae h₂,firstSize,
    firstSize,add_add_add_comm]
  exact add_le_add (size₁_differential_add hu.1.weak hw.1.weak)
    (eLpNorm_add_le hu.2.1 hw.2.1 (by norm_num))

theorem IsFirstPair.map (hu : IsFirstPair G u) {T : 𝕜 →L[ℝ] 𝕜'} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ z, ‖T z‖ ≤ k * ‖z‖) :
    IsFirstPair G (Pair.map T u) ∧
      firstSize G (Pair.map T u) ≤ ENNReal.ofReal k * firstSize G u := by
  have h₁ := Pair.map_fst T u
  have h₂ : ((Pair.map T u).2 : X → 𝕜') =ᵐ[G.measure] T ∘ u.2 :=
    G.measure_ac.ae_le (Pair.map_snd T u)
  refine ⟨⟨(hu.1.comp T).congr h₁.symm,(T.comp_memLp' hu.2).ae_eq h₂.symm⟩,?_⟩
  rw [firstSize,differential_congr h₁,eLpNorm_congr_ae h₂,firstSize,mul_add]
  exact add_le_add (size₁_differential_comp hu.1.weak hk hT)
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun x => hT _) 2)

theorem IsGraphPair.add {η : ℝ} (hu : IsGraphPair G u) (hw : IsGraphPair G w) :
    IsGraphPair G (u + w) ∧ graphSize η G (u + w) ≤ graphSize η G u + graphSize η G w := by
  have h₁ := AEEqFun.coeFn_add u.1 w.1
  have h₂ := AEEqFun.coeFn_add u.2 w.2
  refine ⟨⟨(hu.1.add hw.1).congr h₁.symm,(hu.2.1.add hw.2.1).congr h₂.symm,
    (hu.2.2.add hw.2.2 hu.1 hw.1).congr h₁.symm⟩,?_⟩
  rw [graphSize,Prod.fst_add,Prod.snd_add,differential_congr h₁,differential_congr h₂,
    hessian_congr h₁]
  have a₁ := size₂_hessian_add hu.1 hw.1 hu.2.2 hw.2.2
  have a₂ := size₁_differential_add (G := G) hu.2.1.weak hw.2.1.weak
  have a₃ := size₁_differential_add (G := G) hu.1.weak hw.1.weak
  calc _ ≤ size₂ G (hessian G u.1) + size₂ G (hessian G w.1) +
        (size₁ G (differential u.2) + size₁ G (differential w.2)) +
          ENNReal.ofReal η * (size₁ G (differential u.1) + size₁ G (differential w.1)) :=
        add_le_add (add_le_add a₁ a₂) (mul_le_mul_right a₃ _)
    _ = _ := by rw [graphSize,graphSize]; ring

theorem IsGraphPair.map {η : ℝ} (hu : IsGraphPair G u) {T : 𝕜 →L[ℝ] 𝕜'} {k : ℝ} (hk : 0 ≤ k)
    (hT : ∀ z, ‖T z‖ ≤ k * ‖z‖) : IsGraphPair G (Pair.map T u) ∧
      graphSize η G (Pair.map T u) ≤ ENNReal.ofReal k * graphSize η G u := by
  have h₁ := Pair.map_fst T u
  have h₂ := Pair.map_snd T u
  refine ⟨⟨(hu.1.comp T).congr h₁.symm,(hu.2.1.comp T).congr h₂.symm,
    (hu.2.2.comp hu.1 T).congr h₁.symm⟩,?_⟩
  rw [graphSize,differential_congr h₁,differential_congr h₂,hessian_congr h₁]
  calc _ ≤ ENNReal.ofReal k * size₂ G (hessian G u.1) +
        ENNReal.ofReal k * size₁ G (differential u.2) +
          ENNReal.ofReal η * (ENNReal.ofReal k * size₁ G (differential u.1)) :=
        add_le_add (add_le_add (size₂_hessian_comp hu.1 hu.2.2 hk hT)
          (size₁_differential_comp hu.2.1.weak hk hT))
            (mul_le_mul_right (size₁_differential_comp hu.1.weak hk hT) _)
    _ = _ := by rw [graphSize]; ring

theorem isFirstPair_zero : IsFirstPair G (0 : Pair 𝕜) :=
  ⟨isFirst_zero.congr AEEqFun.coeFn_zero.symm,
    MemLp.zero.ae_eq (G.measure_ac.ae_le AEEqFun.coeFn_zero.symm)⟩

theorem isGraphPair_zero : IsGraphPair G (0 : Pair 𝕜) :=
  ⟨isFirst_zero.congr AEEqFun.coeFn_zero.symm,isFirst_zero.congr AEEqFun.coeFn_zero.symm,
    isSecond_zero.congr AEEqFun.coeFn_zero.symm⟩

end Pairs

section Seminorm

variable {M : Type*} [AddCommGroup M] [Module 𝕜 M] {S : Submodule 𝕜 M} {N : M → ℝ≥0∞}

/-- An extended size which is finite, subadditive and homogeneous on a submodule. -/
structure SizeOn (S : Submodule 𝕜 M) (N : M → ℝ≥0∞) : Prop where
  finite : ∀ u ∈ S, N u < ⊤
  add : ∀ u ∈ S, ∀ w ∈ S, N (u + w) ≤ N u + N w
  smul : ∀ (c : 𝕜), ∀ u ∈ S, N (c • u) ≤ ENNReal.ofReal ‖c‖ * N u

/-- The seminorm of a size. -/
theorem SizeOn.core (h : SizeOn S N) :
    letI : Norm S := ⟨fun u => (N u).toReal⟩
    SeminormedSpace.Core 𝕜 S := by
  letI : Norm S := ⟨fun u => (N u).toReal⟩
  have hs (c : 𝕜) (u : S) : ‖c • u‖ ≤ ‖c‖ * ‖u‖ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.finite u u.2).ne)
      (h.smul c u u.2)
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg c)] at this
  refine ⟨fun _ => ENNReal.toReal_nonneg,fun c u => (hs c u).antisymm ?_,fun u w => ?_⟩
  · rcases eq_or_ne c 0 with rfl|hc
    · rw [norm_zero,zero_mul]
      exact ENNReal.toReal_nonneg
    · have := mul_le_mul_of_nonneg_left (hs c⁻¹ (c • u)) (norm_nonneg c)
      rwa [inv_smul_smul₀ hc,norm_inv,mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)] at this
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(h.finite u u.2).ne,(h.finite w w.2).ne⟩)
      (h.add u u.2 w w.2)
    rwa [ENNReal.toReal_add (h.finite u u.2).ne (h.finite w w.2).ne] at this

end Seminorm

section Spaces

/-- The first cap space `{(v,w) ∈ L⁶(dμ) × L²(dμ) : dv ∈ L²(dμ)}`. -/
def firstSpace (𝕜 : Type*) [RCLike 𝕜] (G : LeafMetric) : Submodule 𝕜 (Pair 𝕜) where
  carrier := {u | IsFirstPair G u}
  zero_mem' := isFirstPair_zero
  add_mem' hu hw := (IsFirstPair.add hu hw).1
  smul_mem' c u hu := by
    rw [Pair.smul_eq]
    exact (IsFirstPair.map hu (norm_nonneg c) (T := ContinuousLinearMap.mul ℝ 𝕜 c)
      fun z => (norm_mul c z).le).1

/-- The graph space `{(v,w) ∈ L⁶(dμ)² : dv,dw,∇²v ∈ L²(dμ)}`. -/
def graphSpace (𝕜 : Type*) [RCLike 𝕜] (G : LeafMetric) : Submodule 𝕜 (Pair 𝕜) where
  carrier := {u | IsGraphPair G u}
  zero_mem' := isGraphPair_zero
  add_mem' hu hw := (IsGraphPair.add (η := 0) hu hw).1
  smul_mem' c u hu := by
    rw [Pair.smul_eq]
    exact (IsGraphPair.map (η := 0) hu (norm_nonneg c) (T := ContinuousLinearMap.mul ℝ 𝕜 c)
      fun z => (norm_mul c z).le).1

theorem firstSize_on (𝕜 : Type*) [RCLike 𝕜] (G : LeafMetric) :
    SizeOn (firstSpace 𝕜 G) (firstSize G) where
  finite u hu := ENNReal.add_lt_top.mpr ⟨hu.1.square,hu.2.2⟩
  add u hu w hw := (IsFirstPair.add hu hw).2
  smul c u hu := by
    rw [Pair.smul_eq]
    exact (IsFirstPair.map hu (norm_nonneg c) (T := ContinuousLinearMap.mul ℝ 𝕜 c)
      fun z => (norm_mul c z).le).2

theorem graphSize_on (𝕜 : Type*) [RCLike 𝕜] (η : ℝ) (G : LeafMetric) :
    SizeOn (graphSpace 𝕜 G) (graphSize η G) where
  finite u hu := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hu.2.2.square,hu.2.1.square⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.square⟩
  add u hu w hw := (IsGraphPair.add hu hw).2
  smul c u hu := by
    rw [Pair.smul_eq]
    exact (IsGraphPair.map hu (norm_nonneg c) (T := ContinuousLinearMap.mul ℝ 𝕜 c)
      fun z => (norm_mul c z).le).2

/-- The space `E_{0,g}` with the seminorm `N_{0,g}(v,w) = ‖dv‖ + ‖w‖`. -/
def CapFirst (𝕜 : Type*) [RCLike 𝕜] (G : LeafMetric) := ↥(firstSpace 𝕜 G)

/-- The space `E_{*,g}` with the seminorm `N_{*,g}(v,w) = ‖∇²v‖ + ‖dw‖ + η‖dv‖`. -/
def CapGraph (𝕜 : Type*) [RCLike 𝕜] (_η : Ioc (0:ℝ) 1) (G : LeafMetric) := ↥(graphSpace 𝕜 G)

variable {η : Ioc (0:ℝ) 1}

instance : AddCommGroup (CapFirst 𝕜 G) := inferInstanceAs (AddCommGroup ↥(firstSpace 𝕜 G))
instance : Module 𝕜 (CapFirst 𝕜 G) := inferInstanceAs (Module 𝕜 ↥(firstSpace 𝕜 G))
instance : Norm (CapFirst 𝕜 G) := ⟨fun u => (firstSize G u.1).toReal⟩
theorem CapFirst.core : SeminormedSpace.Core 𝕜 (CapFirst 𝕜 G) := (firstSize_on 𝕜 G).core
instance : SeminormedAddCommGroup (CapFirst 𝕜 G) := .ofCore (𝕜 := 𝕜) CapFirst.core
instance : NormedSpace 𝕜 (CapFirst 𝕜 G) := ⟨fun c u => (CapFirst.core.norm_smul c u).le⟩

instance : AddCommGroup (CapGraph 𝕜 η G) := inferInstanceAs (AddCommGroup ↥(graphSpace 𝕜 G))
instance : Module 𝕜 (CapGraph 𝕜 η G) := inferInstanceAs (Module 𝕜 ↥(graphSpace 𝕜 G))
instance : Norm (CapGraph 𝕜 η G) := ⟨fun u => (graphSize η G u.1).toReal⟩
theorem CapGraph.core : SeminormedSpace.Core 𝕜 (CapGraph 𝕜 η G) := (graphSize_on 𝕜 η G).core
instance : SeminormedAddCommGroup (CapGraph 𝕜 η G) := .ofCore (𝕜 := 𝕜) CapGraph.core
instance : NormedSpace 𝕜 (CapGraph 𝕜 η G) := ⟨fun c u => (CapGraph.core.norm_smul c u).le⟩

/-- The seminorm of the first space in extended form. -/
theorem CapFirst.norm_eq (u : CapFirst 𝕜 G) : ENNReal.ofReal ‖u‖ = firstSize G u.1 :=
  ENNReal.ofReal_toReal ((firstSize_on 𝕜 G).finite u.1 u.2).ne

/-- The seminorm of the graph space in extended form. -/
theorem CapGraph.norm_eq (u : CapGraph 𝕜 η G) : ENNReal.ofReal ‖u‖ = graphSize η G u.1 :=
  ENNReal.ofReal_toReal ((graphSize_on 𝕜 η G).finite u.1 u.2).ne

end Spaces

end Curvature.Strategy.CapSpaces
