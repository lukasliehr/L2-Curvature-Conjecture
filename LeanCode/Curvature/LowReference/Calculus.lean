import Curvature.Connection.Temporal.Products
import Curvature.Coulomb.Window.ClassDerivative
import Curvature.Coulomb.Window.Evaluation
import Curvature.Coulomb.Window.Inclusions.Paths
import Curvature.LowReference.SmoothFields

/-!
# Calculation with the coordinate paths

Lemma `st:fd180-8:calculus`. The norm derivatives of a path in `C_b^m` or `H^m` represent the
classical time derivatives of the field, by evaluation at the points of space and by passage to
almost everywhere convergence. This gives the stability of the classes under `∂_t`. The spatial
derivatives are bounded maps from order `m+1` to order m, and commute with `∂_t` on smooth fields.
The inclusions follow from the embeddings of `H^{m+2}` into `C_b^m` and of `H²` into `L^p`, and the
products from the bounded bilinear maps `C_b^m × C_b^m → C_b^m` and `C_b^m × H^m → H^m` and the
product rule.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection.Buffer (Cb H Path)
open Coulomb.Window (BoundedPath LebesguePath SobolevPath class_derivative evaluation)
open Harmonic (X)
open Sobolev (Gradient axis classicalGradient)

variable {s b t : ℝ} {m : ℕ}

/-- Continuous representatives of the same class coincide. -/
theorem continuous_unique {V : Type*} [NormedAddCommGroup V] {f g : X → V} (hf : Continuous f)
    (hg : Continuous g) (h : f =ᵐ[volume] g) : f = g :=
  (hf.ae_eq_iff_eq volume hg).mp h

theorem path_smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hsb : s < b)
    {y : ℝ → F} : Path s b ⊤ y ↔ ContDiffOn ℝ (∞ : ℕ∞ω) y (Icc s b) := by
  rw [Connection.Buffer.Path, if_neg hsb.ne]

theorem path_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hsb : s < b)
    {y : ℝ → F} (h : Path s b ⊤ y) : Path s b ⊤ (derivWithin y (Icc s b)) ∧
      ∀ t ∈ Icc s b, HasDerivWithinAt y (derivWithin y (Icc s b) t) (Icc s b) t := by
  rw [path_smooth hsb] at h ⊢
  exact ⟨h.derivWithin (uniqueDiffOn_Icc hsb) (by simp), fun t ht =>
    (h.differentiableOn (by simp) t ht).hasDerivWithinAt⟩

theorem linear_derivative {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) {y : ℝ → F} {y' : F} {I : Set ℝ}
    (h : HasDerivWithinAt y y' I t) : HasDerivWithinAt (fun r => T (y r)) (T y') I t :=
  T.hasFDerivAt.comp_hasDerivWithinAt t h

/-! ### Norm derivatives and classical derivatives -/

section Bounded

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ChartPoint → V}

theorem bounded_step (hsb : s < b) (hf : ChartSmooth (window s b) f) {F : ℝ → Cb m V}
    (hF : Path s b ⊤ F) (he : ∀ t ∈ Icc s b, Cb.field (F t) = fun x => f (t,x)) :
    Path s b ⊤ (derivWithin F (Icc s b)) ∧ ∀ t ∈ Icc s b,
      Cb.field (derivWithin F (Icc s b) t) = fun x => timeDerivative s b f (t,x) := by
  obtain ⟨hp, hd⟩ := path_derivative hsb hF
  refine ⟨hp, fun t ht => funext fun x => ?_⟩
  have h₁ := (evaluation m x : Cb m V →L[ℝ] V).hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)
  have h₂ := (time_derivative hsb hf ht x).congr (f₁ := evaluation m x ∘ F)
    (fun r hr => congrFun (he r hr) x) (congrFun (he t ht) x)
  exact (uniqueDiffOn_Icc hsb t ht).eq_deriv _ h₁ h₂

/-- The norm jets of a path in `C_b^m` are represented by the classical time derivatives. -/
theorem bounded_jet (hsb : s < b) (hf : ChartSmooth (window s b) f) {F : ℝ → Cb m V}
    (hF : Path s b ⊤ F) (he : ∀ t ∈ Icc s b, Cb.field (F t) = fun x => f (t,x)) (k : ℕ)
    (ht : t ∈ Icc s b) : Cb.field (iteratedDerivWithin k F (Icc s b) t) =
      fun x => ((timeDerivative s b)^[k] f) (t,x) := by
  induction k generalizing f F with
  | zero => exact he t ht
  | succ k ih =>
    obtain ⟨hp, hs⟩ := bounded_step hsb hf hF he
    rw [iteratedDerivWithin_succ']
    exact ih (smooth_time hsb hf) hp hs

namespace ClassC

theorem congr (hf : ClassC s b f) (he : EqOn g f (window s b)) : ClassC s b g where
  smooth := hf.smooth.congr he
  path m := (hf.path m).congr fun _ ht => slice_congr he ht

/-- Smooth paths into the bounded spaces are smooth up to both caps. -/
theorem of_paths [CompleteSpace V] (hsb : s < b)
    (h : ∀ m, BoundedPath s b ⊤ m fun t x => f (t,x)) : ClassC s b f where
  smooth := (smooth_iff hsb).mpr (Coulomb.Window.slab_smooth hsb h)
  path := h

theorem time (hsb : s < b) (hf : ClassC s b f) : ClassC s b (timeDerivative s b f) where
  smooth := smooth_time hsb hf.smooth
  path m := by
    obtain ⟨F, hF, he⟩ := hf.path m
    exact ⟨_, bounded_step hsb hf.smooth hF he⟩

theorem space (hsb : s < b) (hf : ClassC s b f) (p : Fin 3) : ClassC s b (spacePartial p f) where
  smooth := smooth_partial hsb hf.smooth p
  path m := (hf.path (m+1)).partial p

theorem linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hf : ClassC s b f)
    (T : V →L[ℝ] W) : ClassC s b fun z => T (f z) where
  smooth := hf.smooth.map T.contDiff
  path m := (hf.path m).linear T

theorem add (hf : ClassC s b f) (hg : ClassC s b g) : ClassC s b fun z => f z + g z where
  smooth := hf.smooth.add hg.smooth
  path m := (hf.path m).add (hg.path m)

/-- `𝒞𝒞 ⊂ 𝒞`. -/
theorem apply₂ {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (T : U →L[ℝ] V →L[ℝ] W) {u : ChartPoint → U} (hu : ClassC s b u)
    (hf : ClassC s b f) : ClassC s b fun z => T (u z) (f z) where
  smooth := (hu.smooth.map T.contDiff).eval hf.smooth
  path m := (hu.path m).apply₂ T (hf.path m)

theorem const (c : V) : ClassC s b fun _ => c where
  smooth := .const c
  path m := by
    refine Coulomb.Window.boundedPath_const
      ((Cb.exists_iff m _).mpr ⟨contDiff_const, fun α => ?_⟩) _ _
    obtain ⟨c', hc⟩ := Coulomb.Window.derivs_const α.val c
    exact ⟨‖c'‖, fun x => by rw [hc]⟩

/-- The values at one time are bounded. -/
theorem bound (hf : ClassC s b f) (ht : t ∈ Icc s b) : ∃ C, ∀ x : X, ‖f (t,x)‖ ≤ C := by
  obtain ⟨F, -, he⟩ := hf.path 0
  refine ⟨‖F t‖, fun x => ?_⟩
  rw [show f (t,x) = Cb.field (F t) x from (congrFun (he t ht) x).symm]
  exact Cb.norm_le _ x

end ClassC

end Bounded

section Square

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {f g : ChartPoint → V}

theorem square_step (hsb : s < b) (hf : ChartSmooth (window s b) f) {F : ℝ → H m V}
    (hF : Path s b ⊤ F) (he : ∀ t ∈ Icc s b, H.value m (F t) =ᵐ[volume] fun x => f (t,x)) :
    Path s b ⊤ (derivWithin F (Icc s b)) ∧ ∀ t ∈ Icc s b,
      H.value m (derivWithin F (Icc s b) t) =ᵐ[volume] fun x => timeDerivative s b f (t,x) := by
  obtain ⟨hp, hd⟩ := path_derivative hsb hF
  refine ⟨hp, fun t ht => ?_⟩
  have h₁ := linear_derivative (H.value m) (hd t ht)
  have h₂ : ∀ᵐ x : X, HasDerivWithinAt (fun r => f (r,x)) (timeDerivative s b f (t,x))
      (Icc s b) t := .of_forall fun x => time_derivative hsb hf ht x
  have h₃ := class_derivative (f := fun r x => f (r,x)) (uniqueDiffOn_Icc hsb t ht) ht h₁ he h₂
  exact h₃

/-- The norm jets of a path in `H^m` are represented by the classical time derivatives. -/
theorem square_jet (hsb : s < b) (hf : ChartSmooth (window s b) f) {F : ℝ → H m V}
    (hF : Path s b ⊤ F) (he : ∀ t ∈ Icc s b, H.value m (F t) =ᵐ[volume] fun x => f (t,x)) (k : ℕ)
    (ht : t ∈ Icc s b) : H.value m (iteratedDerivWithin k F (Icc s b) t) =ᵐ[volume]
      fun x => ((timeDerivative s b)^[k] f) (t,x) := by
  induction k generalizing f F with
  | zero => exact he t ht
  | succ k ih =>
    obtain ⟨hp, hs⟩ := square_step hsb hf hF he
    rw [iteratedDerivWithin_succ']
    exact ih (smooth_time hsb hf) hp hs

namespace ClassH

theorem congr (hf : ClassH s b f) (he : EqOn g f (window s b)) : ClassH s b g where
  smooth := hf.smooth.congr he
  path m := (hf.path m).congr fun _ ht => slice_congr he ht

theorem time (hsb : s < b) (hf : ClassH s b f) : ClassH s b (timeDerivative s b f) where
  smooth := smooth_time hsb hf.smooth
  path m := by
    obtain ⟨F, hF, he⟩ := hf.path m
    exact ⟨_, square_step hsb hf.smooth hF he⟩

theorem space (hsb : s < b) (hf : ClassH s b f) (p : Fin 3) : ClassH s b (spacePartial p f) where
  smooth := smooth_partial hsb hf.smooth p
  path m := (hf.path (m+1)).partial (fun _ ht => slice_smooth hf.smooth ht) p

theorem gradient (hsb : s < b) (hf : ClassH s b f) : ClassH s b (spaceGradient f) where
  smooth := smooth_gradient hsb hf.smooth
  path m := (hf.path (m+1)).gradient fun _ ht => slice_smooth hf.smooth ht

theorem linear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hf : ClassH s b f) (T : V →L[ℝ] W) : ClassH s b fun z => T (f z) where
  smooth := hf.smooth.map T.contDiff
  path m := (hf.path m).linear T

theorem add (hf : ClassH s b f) (hg : ClassH s b g) : ClassH s b fun z => f z + g z where
  smooth := hf.smooth.add hg.smooth
  path m := (hf.path m).add (hg.path m)

theorem sum {ι : Type*} (S : Finset ι) {u : ι → ChartPoint → V} (h : ∀ i ∈ S, ClassH s b (u i)) :
    ClassH s b fun z => ∑ i ∈ S, u i z where
  smooth := .sum S fun i hi => (h i hi).smooth
  path m := SobolevPath.sum S fun i hi => (h i hi).path m

/-- `𝒞ℋ ⊂ ℋ`. -/
theorem apply₂ {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (T : U →L[ℝ] V →L[ℝ] W)
    {u : ChartPoint → U} (hu : ClassC s b u) (hf : ClassH s b f) :
    ClassH s b fun z => T (u z) (f z) where
  smooth := (hu.smooth.map T.contDiff).eval hf.smooth
  path m := SobolevPath.apply₂ T (hu.path m) (hf.path m)

/-- `ℋ ⊂ 𝒞`, by the embedding of `H^{m+2}` into `C_b^m`. -/
theorem toC (hf : ClassH s b f) : ClassC s b f where
  smooth := hf.smooth
  path m := (hf.path (m+2)).bounded fun _ ht => (slice_smooth hf.smooth ht).continuous

/-- Fields of `ℋ` are smooth paths in `L^p` for `2 ≤ p ≤ ∞`. -/
theorem lebesgue (hf : ClassH s b f) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    LebesguePath p s b ⊤ fun t x => f (t,x) := (hf.path 2).power p hp

/-- Fields of `ℋ` are continuous into `L^p` for `2 ≤ p ≤ ∞`. -/
theorem continuous (hsb : s < b) (hf : ClassH s b f) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 2 ≤ p) :
    ∃ F : ℝ → Lp V p (volume : Measure X), ContinuousOn F (Icc s b) ∧
      ∀ t ∈ Icc s b, F t =ᵐ[volume] fun x => f (t,x) := by
  obtain ⟨F, hF, he⟩ := hf.lebesgue p hp
  exact ⟨F, ((path_smooth hsb).mp hF).continuousOn, he⟩

/-- `ℋ ⊂ 𝒩`. -/
theorem toN (hsb : s < b) (hf : ClassH s b f) : ClassN s b f where
  bounded := hf.toC
  gradient := hf.gradient hsb
  six t ht := by
    haveI : Fact ((1:ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
    exact (hf.lebesgue 6 (by norm_num)).memLp ht

end ClassH

/-- The gradient belongs to `ℋ` if and only if all partial derivatives do. -/
theorem gradient_iff :
    ClassH s b (spaceGradient f) ↔ ∀ p, ClassH s b (spacePartial p f) := by
  constructor
  · exact fun h p => h.linear (PiLp.proj 2 (fun _ : Fin 3 => V) p : Gradient 3 V →L[ℝ] V)
  · intro h
    let ι (p : Fin 3) : V →L[ℝ] Gradient 3 V :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => V) p)
    refine (ClassH.sum Finset.univ fun p _ => (h p).linear (ι p)).congr fun z _ => ?_
    refine PiLp.ext fun q => ?_
    change spacePartial q f z = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact ((Finset.sum_eq_single q (fun p _ hp => Pi.single_eq_of_ne (Ne.symm hp) _)
      fun hq => (hq (Finset.mem_univ q)).elim).trans (Pi.single_eq_same q _)).symm

namespace ClassB

theorem congr (hf : ClassB s b f) (he : EqOn g f (window s b)) : ClassB s b g where
  bounded := hf.bounded.congr he
  gradient := hf.gradient.congr (spaceGradient_congr he)

theorem of_partials (hf : ClassC s b f) (h : ∀ p, ClassH s b (spacePartial p f)) :
    ClassB s b f := ⟨hf, gradient_iff.mpr h⟩

/-- The spatial derivatives send `ℬ` into `ℋ`. -/
theorem partialH (hf : ClassB s b f) (p : Fin 3) : ClassH s b (spacePartial p f) :=
  hf.gradient.linear (PiLp.proj 2 (fun _ : Fin 3 => V) p : Gradient 3 V →L[ℝ] V)

theorem time (hsb : s < b) (hf : ClassB s b f) : ClassB s b (timeDerivative s b f) where
  bounded := hf.bounded.time hsb
  gradient := (hf.gradient.time hsb).congr fun _ hz =>
    (time_gradient hsb hf.bounded.smooth hz).symm

theorem space (hsb : s < b) (hf : ClassB s b f) (p : Fin 3) : ClassB s b (spacePartial p f) :=
  ((hf.partialH p).toN hsb).toClassB

theorem const (c : V) : ClassB s b fun _ => c :=
  of_partials (.const c) fun p => by
    rw [partial_const]
    exact ⟨.const 0, fun _ => Coulomb.Window.sobolevPath_zero⟩

theorem linear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hf : ClassB s b f) (T : V →L[ℝ] W) : ClassB s b fun z => T (f z) :=
  of_partials (hf.bounded.linear T) fun p => ((hf.partialH p).linear T).congr fun _ hz =>
    partial_linear hf.bounded.smooth T hz p

theorem add (hf : ClassB s b f) (hg : ClassB s b g) : ClassB s b fun z => f z + g z :=
  of_partials (hf.bounded.add hg.bounded) fun p => ((hf.partialH p).add (hg.partialH p)).congr
    fun _ hz => partial_add hf.bounded.smooth hg.bounded.smooth hz p

/-- `ℬℬ ⊂ ℬ`, by the product rule `D(uv) = (Du)v + uDv`. -/
theorem apply₂ {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {u : ChartPoint → U} (hu : ClassB s b u) (hf : ClassB s b f) :
    ClassB s b fun z => T (u z) (f z) := by
  refine of_partials (hu.bounded.apply₂ T hf.bounded) fun p => ?_
  refine ((ClassH.apply₂ T.flip hf.bounded (hu.partialH p)).add
    (ClassH.apply₂ T hu.bounded (hf.partialH p))).congr fun z hz => ?_
  have h₁ := ((slice_smooth hu.bounded.smooth hz.1).differentiable (by simp) z.2).hasFDerivAt
  have h₂ := ((slice_smooth hf.bounded.smooth hz.1).differentiable (by simp) z.2).hasFDerivAt
  have hd := (T.hasFDerivAt.comp z.2 h₁).clm_apply h₂
  change fderiv ℝ (fun x : X => T (u (z.1,x)) (f (z.1,x))) z.2 (axis p) = _
  rw [show fderiv ℝ (fun x : X => T (u (z.1,x)) (f (z.1,x))) z.2 = _ from hd.fderiv]
  exact add_comm _ _

end ClassB

namespace ClassN

theorem congr (hf : ClassN s b f) (he : EqOn g f (window s b)) : ClassN s b g where
  toClassB := hf.toClassB.congr he
  six t ht := by
    rw [slice_congr he ht]
    exact hf.six t ht

theorem linear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hf : ClassN s b f) (T : V →L[ℝ] W) : ClassN s b fun z => T (f z) where
  toClassB := hf.toClassB.linear T
  six t ht := T.comp_memLp' (hf.six t ht)

theorem add (hf : ClassN s b f) (hg : ClassN s b g) : ClassN s b fun z => f z + g z where
  toClassB := hf.toClassB.add hg.toClassB
  six t ht := (hf.six t ht).add (hg.six t ht)

/-- `ℬ𝒩 ⊂ 𝒩`. -/
theorem apply₂ {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : U →L[ℝ] V →L[ℝ] W) {u : ChartPoint → U} (hu : ClassB s b u) (hf : ClassN s b f) :
    ClassN s b fun z => T (u z) (f z) where
  toClassB := hu.apply₂ T hf.toClassB
  six t ht := by
    obtain ⟨C, hC⟩ := hu.bounded.bound ht
    have hs := slice_smooth (hu.apply₂ T hf.toClassB).bounded.smooth ht
    refine (hf.six t ht).of_le_mul (c := ‖T‖ * C) hs.continuous.aestronglyMeasurable
      (.of_forall fun x => (T.le_opNorm₂ _ _).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg T))
      (norm_nonneg _)

end ClassN

/-- The products of the classes for a fixed bilinear map on the value spaces. -/
theorem class_products {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (T : U →ₗ[ℝ] V →ₗ[ℝ] W) {u : ChartPoint → U} :
    (ClassC s b u → ClassC s b f → ClassC s b fun z => T (u z) (f z)) ∧
    (ClassC s b u → ClassH s b f → ClassH s b fun z => T (u z) (f z)) ∧
    (ClassB s b u → ClassB s b f → ClassB s b fun z => T (u z) (f z)) ∧
    (ClassB s b u → ClassN s b f → ClassN s b fun z => T (u z) (f z)) :=
  ⟨fun hu hf => hu.apply₂ (Coulomb.Window.bilinear T) hf,
    fun hu hf => ClassH.apply₂ (Coulomb.Window.bilinear T) hu hf,
    fun hu hf => hu.apply₂ (Coulomb.Window.bilinear T) hf,
    fun hu hf => ClassN.apply₂ (Coulomb.Window.bilinear T) hu hf⟩

/-- Continuous paths of arrays in `L^p` and `L^q` have a continuous product in `L^r` if
`1/p + 1/q = 1/r`. -/
theorem lebesgue_product {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W] {p q r : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] (h : p⁻¹ + q⁻¹ = r⁻¹) (T : U →ₗ[ℝ] V →ₗ[ℝ] W)
    {I : Set ℝ} {u : ℝ → Lp U p (volume : Measure X)} {v : ℝ → Lp V q (volume : Measure X)}
    (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    ∃ w : ℝ → Lp W r (volume : Measure X), ContinuousOn w I ∧
      ∀ t, w t =ᵐ[volume] fun x => T (u t x) (v t x) := by
  haveI : ENNReal.HolderTriple p q r := ⟨h⟩
  let L := (Coulomb.Window.bilinear T).holderL (volume : Measure X) p q r
  exact ⟨fun t => L (u t) (v t), (L.continuous.comp_continuousOn hu).clm_apply hv, fun t =>
    (Coulomb.Window.bilinear T).coeFn_holder (u t) (v t)⟩

end Square

end Curvature.LowReference
