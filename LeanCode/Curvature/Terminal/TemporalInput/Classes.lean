import Curvature.Connection.Fermi.Gradients
import Curvature.LowReference.Cover

/-!
# Bounded fields with square integrable gradients and values in `L⁶`

For Lemma `st:fd198-1:temporal-input`. The class `SixClass` consists of the fields of `ClassB` which
also form a smooth path in `L⁶(dx)`. The norm derivative of such a path is represented by the
classical time derivative, so the class is closed under time derivatives. It is also closed under
sums and under products with fields of `ClassB`, and it contains `ClassH`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Curvature.Sobolev.Homogeneous
noncomputable section

namespace Curvature.Terminal

open Bel (ChartPoint)
open Connection.Fermi (gradient_comp)
open Coulomb.Window (BoundedPath LebesguePath SobolevPath class_derivative)
open Harmonic (X)
open LowReference (ClassB ClassC ClassH path_derivative time_derivative timeDerivative window)
open Sobolev (classicalGradient)

variable {s b : ℝ} {U V W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Bounded paths of all orders with square integrable gradient paths of all orders. -/
theorem classB_of_paths (hsb : s < b) {f : ChartPoint → V}
    (h : ∀ m, BoundedPath s b ⊤ m fun t x => f (t,x))
    (h' : ∀ m, SobolevPath s b ⊤ m fun t => classicalGradient fun x : X => f (t,x)) :
    ClassB s b f :=
  have hc : ClassC s b f := .of_paths hsb h
  .of_partials hc fun p => ⟨(hc.space hsb p).smooth,fun m => (h' m).component p⟩

/-- A smooth function of a field of `ClassB`. -/
theorem classB_comp (hsb : s < b) {Ψ : U → W} (hΨ : ContDiff ℝ ∞ Ψ) {f : ChartPoint → U}
    (hf : ClassB s b f) : ClassB s b fun z => Ψ (f z) :=
  classB_of_paths hsb (fun m => (hf.bounded.path m).comp hΨ) fun m =>
    gradient_comp hΨ (fun _ ht => contDiff_infty.mpr fun k => (hf.bounded.path k).contDiff ht)
      (hf.bounded.path m) (hf.gradient.path m)

/-- The fields of `ClassB` which form a smooth path in `L⁶(dx)`. -/
structure SixClass (s b : ℝ) (f : ChartPoint → V) : Prop extends ClassB s b f where
  six : LebesguePath 6 s b ⊤ fun t x => f (t,x)

namespace SixClass

variable {f g : ChartPoint → V}

theorem congr (hf : SixClass s b f) (he : EqOn g f (window s b)) : SixClass s b g where
  toClassB := hf.toClassB.congr he
  six := hf.six.congr fun _ ht => .of_forall fun x => (he ⟨ht,mem_univ x⟩).symm

theorem time (hsb : s < b) (hf : SixClass s b f) : SixClass s b (timeDerivative s b f) where
  toClassB := hf.toClassB.time hsb
  six := by
    obtain ⟨F,hF,he⟩ := hf.six
    obtain ⟨hp,hd⟩ := path_derivative hsb hF
    exact ⟨_,hp,fun t ht => class_derivative (uniqueDiffOn_Icc hsb t ht) ht (hd t ht) he
      (.of_forall fun x => time_derivative hsb hf.bounded.smooth ht x)⟩

theorem linear (hf : SixClass s b f) (T : V →L[ℝ] W) : SixClass s b fun z => T (f z) where
  toClassB := hf.toClassB.linear T
  six := hf.six.linear T

theorem add (hf : SixClass s b f) (hg : SixClass s b g) : SixClass s b fun z => f z + g z where
  toClassB := hf.toClassB.add hg.toClassB
  six := hf.six.add hg.six

theorem zero : SixClass s b fun _ => (0 : V) where
  toClassB := .const 0
  six := Coulomb.Window.lebesguePath_zero

theorem sum {ι : Type*} (S : Finset ι) {u : ι → ChartPoint → V}
    (h : ∀ i ∈ S, SixClass s b (u i)) : SixClass s b fun z => ∑ i ∈ S, u i z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i S)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Products with fields of `ClassB`. -/
theorem apply₂ (T : U →L[ℝ] V →L[ℝ] W) {u : ChartPoint → U} (hu : ClassB s b u)
    (hf : SixClass s b f) : SixClass s b fun z => T (u z) (f z) where
  toClassB := hu.apply₂ T hf.toClassB
  six := LebesguePath.apply₂ (p := ⊤) (q := 6) (s := 6) T
    (hu.bounded.path 0).toMultiplier.lebesgue hf.six

/-- Two derivatives in `L²` control the norm of `L⁶`. -/
theorem of_square (hsb : s < b) (hf : ClassH s b f) : SixClass s b f where
  bounded := hf.toC
  gradient := hf.gradient hsb
  six := hf.lebesgue 6 (by norm_num)

/-- The norms are continuous in time. -/
theorem continuous (hf : SixClass s b f) : LebesguePath 6 s b 0 (fun t (x : X) => f (t,x)) ∧
    ∀ m : ℕ, SobolevPath s b 0 m fun t => classicalGradient fun x : X => f (t,x) := by
  refine ⟨?_,fun m => ?_⟩
  · obtain ⟨F,hF,he⟩ := hf.six
    exact ⟨F,Coulomb.Window.path_mono bot_le hF,he⟩
  · obtain ⟨F,hF,he⟩ := hf.gradient.path m
    exact ⟨F,Coulomb.Window.path_mono bot_le hF,he⟩

/-- An array belongs to the class if its entries do. -/
theorem array {ι : Type*} [Fintype ι] {f : ChartPoint → EuclideanSpace ℝ ι}
    (h : ∀ k, SixClass s b fun z => f z k) : SixClass s b f := by
  classical
  have hs := sum Finset.univ fun k _ => (h k).linear
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1:ℝ)))
  refine hs.congr fun z _ => PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum,Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · exact fun hj => absurd (Finset.mem_univ j) hj

end SixClass
end Curvature.Terminal
