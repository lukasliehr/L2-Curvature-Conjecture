import Curvature.Restart.Completed.Spaces.Frames
import Curvature.Strategy.CapSpaces.Tests

/-!
# Real cap spaces as real parts of the complex ones

Part 7, `st:fd039-1:real-cap`. The inclusion of the real numbers and the real part act on all four
spaces, since the weak derivatives commute with real linear maps of the values and the Hessian has
real coefficients. The inclusion preserves the seminorms and the real part is a contraction which
inverts it. Completeness, density of compact smooth pairs and strong continuity of the Hessian pass
through this retraction. The arguments use only a pair of contractions with this property.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology
noncomputable section

namespace Curvature.Strategy.CapSpaces

open Chart (Form christoffel)
open Sobolev (Domain axis Gradient HasWeakDeriv)
open Sobolev.Homogeneous (Test)
open Restart.Completed (Square frameArr arr₂ frameArr_axis)

local notation "X" => Domain 3

variable {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] {G : LeafMetric} {η : Ioc (0:ℝ) 1}

section Retract

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A uniformly continuous section into a complete space and a continuous retraction. -/
theorem complete_retract [CompleteSpace F] {i : E → F} {r : F → E} (hi : UniformContinuous i)
    (hr : Continuous r) (h : ∀ u, r (i u) = u) : CompleteSpace E := by
  refine ⟨fun {f} hf => ?_⟩
  obtain ⟨y,hy⟩ := CompleteSpace.complete (hf.map hi)
  refine ⟨r y,?_⟩
  have ht : Tendsto r (map i f) (𝓝 (r y)) := (hr.tendsto y).mono_left hy
  rwa [Tendsto,Filter.map_map,show r ∘ i = id from funext h,Filter.map_id] at ht

theorem dense_retract {S S' : Type*} {r : F → E} (hr : Continuous r) (hs : Function.Surjective r)
    {a : S → F} {b : S' → E} {c : S → S'} (h : ∀ s, r (a s) = b (c s)) (ha : DenseRange a) :
    DenseRange b := by
  have hd := hs.denseRange.comp ha hr
  rw [show r ∘ a = b ∘ c from funext h] at hd
  exact hd.mono (range_comp_subset_range c b)

end Retract

section Maps

/-- A real linear map of the values acts on the first space. -/
def CapFirst.map (T : 𝕜 →L[ℝ] 𝕜') : CapFirst 𝕜 G →+ CapFirst 𝕜' G :=
  AddMonoidHom.mk' (fun u => ⟨Pair.map T u.1,(IsFirstPair.map u.2 (norm_nonneg T) T.le_opNorm).1⟩)
    fun _ _ => Subtype.ext (map_add (Pair.map T) _ _)

/-- A real linear map of the values acts on the graph space. -/
def CapGraph.map (T : 𝕜 →L[ℝ] 𝕜') : CapGraph 𝕜 η G →+ CapGraph 𝕜' η G :=
  AddMonoidHom.mk' (fun u => ⟨Pair.map T u.1,
    (IsGraphPair.map (η := 0) u.2 (norm_nonneg T) T.le_opNorm).1⟩)
    fun _ _ => Subtype.ext (map_add (Pair.map T) _ _)

variable {T : 𝕜 →L[ℝ] 𝕜'} {R : 𝕜' →L[ℝ] 𝕜}

theorem CapFirst.norm_map (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (u : CapFirst 𝕜 G) :
    ‖CapFirst.map T u‖ ≤ ‖u‖ := by
  have h := (IsFirstPair.map u.2 zero_le_one (T := T) fun z => (one_mul ‖z‖).symm ▸ hT z).2
  rw [ENNReal.ofReal_one,one_mul] at h
  exact ENNReal.toReal_mono ((firstSize_on 𝕜 G).finite u.1 u.2).ne h

theorem CapGraph.norm_map (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (u : CapGraph 𝕜 η G) :
    ‖CapGraph.map T u‖ ≤ ‖u‖ := by
  have h := (IsGraphPair.map (η := η) u.2 zero_le_one (T := T)
    fun z => (one_mul ‖z‖).symm ▸ hT z).2
  rw [ENNReal.ofReal_one,one_mul] at h
  exact ENNReal.toReal_mono ((graphSize_on 𝕜 η G).finite u.1 u.2).ne h

theorem Pair.map_retract (h : ∀ z, R (T z) = z) (u : Pair 𝕜) : Pair.map R (Pair.map T u) = u := by
  refine Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext ?_)
  · filter_upwards [Pair.map_fst R (Pair.map T u),Pair.map_fst T u] with x h₁ h₂
    rw [h₁,Function.comp_apply,h₂,Function.comp_apply,h]
  · filter_upwards [Pair.map_snd R (Pair.map T u),Pair.map_snd T u] with x h₁ h₂
    rw [h₁,Function.comp_apply,h₂,Function.comp_apply,h]

/-- A real linear map of the values commutes with multiplication by real numbers. -/
theorem Pair.map_real (T : 𝕜 →L[ℝ] 𝕜') (r : ℝ) (u : Pair 𝕜) :
    Pair.map T ((r:𝕜) • u) = (r:𝕜') • Pair.map T u := by
  have ht (z : 𝕜) : T ((r:𝕜) * z) = (r:𝕜') * T z := by
    rw [← RCLike.real_smul_eq_coe_mul,map_smul,RCLike.real_smul_eq_coe_mul]
  refine Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext ?_)
  · filter_upwards [Pair.map_fst T ((r:𝕜) • u),AEEqFun.coeFn_smul (r:𝕜) u.1,Pair.map_fst T u,
      AEEqFun.coeFn_smul (r:𝕜') (Pair.map T u).1] with x h₁ h₂ h₃ h₄
    simp only [Prod.smul_fst] at h₁ ⊢
    rw [h₁,h₄,Function.comp_apply,h₂,Pi.smul_apply,Pi.smul_apply,h₃]
    exact ht _
  · filter_upwards [Pair.map_snd T ((r:𝕜) • u),AEEqFun.coeFn_smul (r:𝕜) u.2,Pair.map_snd T u,
      AEEqFun.coeFn_smul (r:𝕜') (Pair.map T u).2] with x h₁ h₂ h₃ h₄
    simp only [Prod.smul_snd] at h₁ ⊢
    rw [h₁,h₄,Function.comp_apply,h₂,Pi.smul_apply,Pi.smul_apply,h₃]
    exact ht _

variable (hT : ∀ z, ‖T z‖ ≤ ‖z‖) (hR : ∀ z, ‖R z‖ ≤ ‖z‖) (h : ∀ z, R (T z) = z)
include hT hR h

/-- Both maps on the first space, with the preserved seminorm. -/
theorem CapFirst.retract (u : CapFirst 𝕜 G) :
    CapFirst.map R (CapFirst.map T u) = u ∧ ‖CapFirst.map T u‖ = ‖u‖ := by
  have he : CapFirst.map R (CapFirst.map T u) = u := Subtype.ext (Pair.map_retract h u.1)
  refine ⟨he,(CapFirst.norm_map hT u).antisymm ?_⟩
  conv_lhs => rw [← he]
  exact CapFirst.norm_map hR _

theorem CapGraph.retract (u : CapGraph 𝕜 η G) :
    CapGraph.map R (CapGraph.map T u) = u ∧ ‖CapGraph.map T u‖ = ‖u‖ := by
  have he : CapGraph.map R (CapGraph.map T u) = u := Subtype.ext (Pair.map_retract h u.1)
  refine ⟨he,(CapGraph.norm_map hT u).antisymm ?_⟩
  conv_lhs => rw [← he]
  exact CapGraph.norm_map hR _

theorem CapFirst.complete [CompleteSpace (CapFirst 𝕜' G)] : CompleteSpace (CapFirst 𝕜 G) :=
  complete_retract
    (AddMonoidHomClass.uniformContinuous_of_bound (CapFirst.map (G := G) T) 1 fun u =>
      (CapFirst.norm_map hT u).trans_eq (one_mul _).symm)
    (AddMonoidHomClass.uniformContinuous_of_bound (CapFirst.map (G := G) R) 1 fun u =>
      (CapFirst.norm_map hR u).trans_eq (one_mul _).symm).continuous
    fun u => (CapFirst.retract hT hR h u).1

theorem CapGraph.complete [CompleteSpace (CapGraph 𝕜' η G)] : CompleteSpace (CapGraph 𝕜 η G) :=
  complete_retract
    (AddMonoidHomClass.uniformContinuous_of_bound (CapGraph.map (η := η) (G := G) T) 1 fun u =>
      (CapGraph.norm_map hT u).trans_eq (one_mul _).symm)
    (AddMonoidHomClass.uniformContinuous_of_bound (CapGraph.map (η := η) (G := G) R) 1 fun u =>
      (CapGraph.norm_map hR u).trans_eq (one_mul _).symm).continuous
    fun u => (CapGraph.retract hT hR h u).1

theorem CapFirst.dense (hd : DenseRange (testFirst (𝕜 := 𝕜') G)) :
    DenseRange (testFirst (𝕜 := 𝕜) G) :=
  dense_retract
    (AddMonoidHomClass.uniformContinuous_of_bound (CapFirst.map (G := G) R) 1 fun u =>
      (CapFirst.norm_map hR u).trans_eq (one_mul _).symm).continuous
    (fun u => ⟨_,(CapFirst.retract hT hR h u).1⟩) (a := testFirst G) (c := mapTest R)
    (fun z => Subtype.ext (map_testPair R z)) hd

theorem CapGraph.dense (hd : DenseRange (testGraph (𝕜 := 𝕜') η G)) :
    DenseRange (testGraph (𝕜 := 𝕜) η G) :=
  dense_retract
    (AddMonoidHomClass.uniformContinuous_of_bound (CapGraph.map (η := η) (G := G) R) 1 fun u =>
      (CapGraph.norm_map hR u).trans_eq (one_mul _).symm).continuous
    (fun u => ⟨_,(CapGraph.retract hT hR h u).1⟩) (a := testGraph η G) (c := mapTest R)
    (fun z => Subtype.ext (map_testPair R z)) hd

end Maps

section Path

/-- A real linear map of the values acts on arrays of rank two. -/
def mapArr (T : 𝕜 →L[ℝ] 𝕜') : Gradient 3 (Gradient 3 𝕜) →L[ℝ] Gradient 3 (Gradient 3 𝕜') :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => T (a i j)
      map_add' := fun a b => PiLp.ext fun i => PiLp.ext fun j => map_add T (a i j) (b i j)
      map_smul' := fun c a => PiLp.ext fun i => PiLp.ext fun j => map_smul T c (a i j) }

/-- The Hessian commutes with a real linear map of the values. This holds for every smooth metric
as soon as the second weak derivatives exist. -/
theorem hessian_map {v : X → 𝕜} (G' : LeafMetric) (hv : IsFirst G v) (hv' : IsSecond G v)
    (T : 𝕜 →L[ℝ] 𝕜') : hessian G' (T ∘ v) =ᵐ[volume]
      fun x => (ContinuousLinearMap.compL ℝ X 𝕜 𝕜' T).comp (hessian G' v x) :=
  (hessian_comp hv.weak ⟨_,(hessian_spec hv'.weak).change G'⟩ T).2

/-- Continuity of the Hessian in `L²(dx)` along a path of pairs passes from the values `T ∘ v` to
the values `v` when `T` has a left inverse. The metric and the frame may be different at each
time. -/
theorem hessian_path {J : Type*} [TopologicalSpace J] {T : 𝕜 →L[ℝ] 𝕜'} {R : 𝕜' →L[ℝ] 𝕜}
    (h : ∀ z, R (T z) = z) (u : J → CapGraph 𝕜 η G) (g : J → LeafMetric)
    (e : J → X → Fin 3 → X) (H : C(J,Square (Gradient 3 (Gradient 3 𝕜'))))
    (hH : ∀ t, (H t : X → Gradient 3 (Gradient 3 𝕜')) =ᵐ[volume]
      fun x => frameArr (e t x) (hessian (g t) (T ∘ (u t).1.1) x)) :
    ∃ H' : C(J,Square (Gradient 3 (Gradient 3 𝕜))), ∀ t,
      (H' t : X → Gradient 3 (Gradient 3 𝕜)) =ᵐ[volume]
        fun x => frameArr (e t x) (hessian (g t) (u t).1.1 x) := by
  refine ⟨⟨fun t => (mapArr R).compLpL 2 volume (H t),
    ((mapArr R).compLpL 2 volume).continuous.comp H.continuous⟩,fun t => ?_⟩
  refine ((mapArr R).coeFn_compLpL (H t)).trans ?_
  filter_upwards [hH t,hessian_map (g t) (u t).2.1 (u t).2.2.2 T] with x h₁ h₂
  rw [h₁,h₂]
  exact PiLp.ext fun i => PiLp.ext fun j => h _

end Path

section Real

open Complex (ofRealCLM reCLM)

/-- On both spaces of every smooth metric the inclusion of the real numbers preserves the seminorm,
and the real part is a contraction which inverts the inclusion. The coordinate spaces are the case
of the Euclidean metric. -/
theorem real_projection (η : Ioc (0:ℝ) 1) (G : LeafMetric) :
    (∀ u : CapFirst ℝ G, CapFirst.map reCLM (CapFirst.map ofRealCLM u) = u ∧
      ‖CapFirst.map ofRealCLM u‖ = ‖u‖) ∧
    (∀ z : CapFirst ℂ G, ‖CapFirst.map reCLM z‖ ≤ ‖z‖) ∧
    (∀ u : CapGraph ℝ η G, CapGraph.map reCLM (CapGraph.map ofRealCLM u) = u ∧
      ‖CapGraph.map ofRealCLM u‖ = ‖u‖) ∧
    ∀ z : CapGraph ℂ η G, ‖CapGraph.map reCLM z‖ ≤ ‖z‖ :=
  have hT (z : ℝ) : ‖ofRealCLM z‖ ≤ ‖z‖ := (Complex.norm_real z).le
  have hR (z : ℂ) : ‖reCLM z‖ ≤ ‖z‖ := Complex.abs_re_le_norm z
  ⟨CapFirst.retract hT hR Complex.ofReal_re,CapFirst.norm_map hR,
    CapGraph.retract hT hR Complex.ofReal_re,CapGraph.norm_map hR⟩

theorem real_pair {z : Pair ℂ} : Pair.map ofRealCLM (Pair.map reCLM z) = z ↔
    ∀ᵐ x, (z.1 x).im = 0 ∧ (z.2 x).im = 0 := by
  have h₁ := Pair.map_fst ofRealCLM (Pair.map reCLM z)
  have h₂ := Pair.map_fst reCLM z
  have k₁ := Pair.map_snd ofRealCLM (Pair.map reCLM z)
  have k₂ := Pair.map_snd reCLM z
  constructor
  · intro h
    rw [h] at h₁ k₁
    filter_upwards [h₁,k₁] with x h₃ k₃
    rw [h₃,k₃]
    exact ⟨Complex.ofReal_im _,Complex.ofReal_im _⟩
  · intro h
    refine Prod.ext (AEEqFun.ext ?_) (AEEqFun.ext ?_)
    · filter_upwards [h₁,h₂,h] with x h₃ h₄ h₅
      rw [h₃,Function.comp_apply,h₄]
      exact Complex.ext rfl h₅.1.symm
    · filter_upwards [k₁,k₂,h] with x h₃ h₄ h₅
      rw [h₃,Function.comp_apply,h₄]
      exact Complex.ext rfl h₅.2.symm

/-- The range of the inclusion consists of the pairs with imaginary part zero almost everywhere. -/
theorem real_subspace (η : Ioc (0:ℝ) 1) (G : LeafMetric) :
    (∀ z : CapFirst ℂ G, (∃ u : CapFirst ℝ G, CapFirst.map ofRealCLM u = z) ↔
      ∀ᵐ x, (z.1.1 x).im = 0 ∧ (z.1.2 x).im = 0) ∧
    ∀ z : CapGraph ℂ η G, (∃ u : CapGraph ℝ η G, CapGraph.map ofRealCLM u = z) ↔
      ∀ᵐ x, (z.1.1 x).im = 0 ∧ (z.1.2 x).im = 0 := by
  refine ⟨fun z => ⟨?_,fun h => ⟨CapFirst.map reCLM z,Subtype.ext (real_pair.mpr h)⟩⟩,
    fun z => ⟨?_,fun h => ⟨CapGraph.map reCLM z,Subtype.ext (real_pair.mpr h)⟩⟩⟩
  · rintro ⟨u,rfl⟩
    exact real_pair.mp (congrArg (Pair.map ofRealCLM)
      (Pair.map_retract (T := ofRealCLM) (R := reCLM) Complex.ofReal_re u.1))
  · rintro ⟨u,rfl⟩
    exact real_pair.mp (congrArg (Pair.map ofRealCLM)
      (Pair.map_retract (T := ofRealCLM) (R := reCLM) Complex.ofReal_re u.1))

/-- Definiteness, completeness and the density of compact smooth pairs pass from the complex spaces
to the real ones. -/
theorem real_spaces (η : Ioc (0:ℝ) 1) (G : LeafMetric) :
    ((∀ z : CapFirst ℂ G, ‖z‖ = 0 → z = 0) → ∀ u : CapFirst ℝ G, ‖u‖ = 0 → u = 0) ∧
    ((∀ z : CapGraph ℂ η G, ‖z‖ = 0 → z = 0) → ∀ u : CapGraph ℝ η G, ‖u‖ = 0 → u = 0) ∧
    (CompleteSpace (CapFirst ℂ G) → CompleteSpace (CapFirst ℝ G)) ∧
    (CompleteSpace (CapGraph ℂ η G) → CompleteSpace (CapGraph ℝ η G)) ∧
    (DenseRange (testFirst (𝕜 := ℂ) G) → DenseRange (testFirst (𝕜 := ℝ) G)) ∧
    (DenseRange (testGraph (𝕜 := ℂ) η G) → DenseRange (testGraph (𝕜 := ℝ) η G)) := by
  have hT (z : ℝ) : ‖ofRealCLM z‖ ≤ ‖z‖ := (Complex.norm_real z).le
  have hR (z : ℂ) : ‖reCLM z‖ ≤ ‖z‖ := Complex.abs_re_le_norm z
  obtain ⟨h₁,-,h₂,-⟩ := real_projection η G
  refine ⟨fun h u hu => ?_,fun h u hu => ?_,fun _ => CapFirst.complete hT hR Complex.ofReal_re,
    fun _ => CapGraph.complete hT hR Complex.ofReal_re,CapFirst.dense hT hR Complex.ofReal_re,
      CapGraph.dense hT hR Complex.ofReal_re⟩
  · rw [← (h₁ u).1,h _ ((h₁ u).2.trans hu),map_zero]
  · rw [← (h₂ u).1,h _ ((h₂ u).2.trans hu),map_zero]

/-- If the Hessian components of the complexified path, in a given basis at each time, form a
continuous path in `L²(dx)`, then so do the components of the real path. This covers the Cartesian
basis, where `frameArr axis = arr₂`, orthonormal frames, and every interval of times. -/
theorem real_hessian_path {J : Type*} [TopologicalSpace J] (u : J → CapGraph ℝ η LeafMetric.euclid)
    (g : J → LeafMetric) (e : J → X → Fin 3 → X) (H : C(J,Square (Gradient 3 (Gradient 3 ℂ))))
    (hH : ∀ t, (H t : X → Gradient 3 (Gradient 3 ℂ)) =ᵐ[volume]
      fun x => frameArr (e t x) (hessian (g t) (fun y => ((u t).1.1 y : ℂ)) x)) :
    ∃ H' : C(J,Square (Gradient 3 (Gradient 3 ℝ))), ∀ t,
      (H' t : X → Gradient 3 (Gradient 3 ℝ)) =ᵐ[volume]
        fun x => frameArr (e t x) (hessian (g t) (u t).1.1 x) :=
  hessian_path (T := ofRealCLM) (R := reCLM) Complex.ofReal_re u g e H hH

end Real

section Field

/-- The map `x + iy ↦ x + iy` from the scalars to the complex numbers. -/
def toComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →L[ℝ] ℂ := RCLike.map 𝕜 ℂ

/-- The map `x + iy ↦ x + iy` to the scalars, which is the real part for real scalars. -/
def ofComplex (𝕜 : Type*) [RCLike 𝕜] : ℂ →L[ℝ] 𝕜 := RCLike.map ℂ 𝕜

theorem field_norm (z : 𝕜) : ‖RCLike.map 𝕜 𝕜' z‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  have hc : RCLike.im (RCLike.I : 𝕜') * RCLike.im (RCLike.I : 𝕜') = RCLike.im (RCLike.I : 𝕜') :=
    RCLike.I_im _
  have h₁ : RCLike.re (RCLike.map 𝕜 𝕜' z) = RCLike.re z := by simp
  have h₂ : RCLike.im (RCLike.map 𝕜 𝕜' z) = RCLike.im z * RCLike.im (RCLike.I : 𝕜') := by simp
  rw [RCLike.norm_sq_eq_def,RCLike.norm_sq_eq_def,h₁,h₂,mul_mul_mul_comm,hc]
  refine add_le_add_right (mul_le_of_le_one_right (mul_self_nonneg _) ?_) _
  nlinarith

theorem toComplex_norm (z : 𝕜) : ‖toComplex 𝕜 z‖ ≤ ‖z‖ := field_norm z

theorem ofComplex_norm (z : ℂ) : ‖ofComplex 𝕜 z‖ ≤ ‖z‖ := field_norm z

theorem ofComplex_toComplex (z : 𝕜) : ofComplex 𝕜 (toComplex 𝕜 z) = z := by
  simp [ofComplex,toComplex]

end Field

end Curvature.Strategy.CapSpaces
