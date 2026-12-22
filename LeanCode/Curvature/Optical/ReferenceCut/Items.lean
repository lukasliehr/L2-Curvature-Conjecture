import Curvature.Cartan.Slab.Product
import Curvature.Geometry.NormalLapse

/-!
# The frame-independent items of a reference slab

For Lemma `st:fd119-1:reference-cut`. `Items` is Definition `st:cartan-wave:slab` (1), (2): the
oriented vacuum metric with a clock of bounded lapse, complete embedded levels, the normal
product identification and zero mean curvature. Any global adapted orthonormal frame turns
these items into a connection setting, and into a reference slab when the frame is Coulomb.
-/

open Filter Module Set Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.ReferenceCut

open Harmonic (X)
open Temporal (Leaf inclusion)

local notation "S" => 𝓘(ℝ,X)

theorem trace_ortho {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold S ∞ N]
    {G : BilinearField S N} (hg : IsRiemannian S G) (B : BilinearField S N) {p : N}
    (b : Basis (Fin 3) ℝ (TangentSpace S p))
    (hb : ∀ i k, G p (b i) (b k) = if i = k then 1 else 0) :
    Initial.trace hg B p = ∑ i, B p (b i) (b i) := by
  have he : (Matrix.of fun i j => hg.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [Initial.trace_components _ _ b,Initial.inverseGram,he,
    Matrix.inv_eq_left_inv (Matrix.one_mul _)]
  simp [Matrix.one_apply]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Items (1), (2) of `st:cartan-wave:slab` over `[a,b]`, with the given leaf charts. The
identification Φ is a smooth diffeomorphism with velocity `nT`. -/
structure Items (g : BilinearField I M) (o : DivCurl.TimeOrientation I g) (J : Time.Domain)
    (t : M → ℝ) (a : J) (b : ℝ) [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] (Φ : ℝ × Leaf J t a → M) : Prop where
  interval : J.carrier = Icc a.val b
  width : b - a.val ≤ 1
  product : NormalLapse.Product (V := X) I g J t Φ
  past : ∀ p, o.future p (-gradient I g t p)
  vacuum : product.metric.toSmoothMetric.Vacuum
  level : ∀ s : J, Connection.Level I S t s.val (inclusion J t s)
  complete : ∀ s : J,
    ((level s).induced product.metric product.clock product.timelike).LengthComplete
  lapse_le : ∀ p, lapse I g t p ≤ 1
  maximal : product.Maximal

namespace Items

variable {g : BilinearField I M} {o : DivCurl.TimeOrientation I g} {J : Time.Domain}
    {t : M → ℝ} {a : J} {b : ℝ} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J t s)] {Φ : ℝ × Leaf J t a → M} (h : Items g o J t a b Φ)

include h

/-- The trace of k in any adapted orthonormal basis. -/
theorem adapted_maximal {p : M} (e : Basis (Fin 4) ℝ (TangentSpace I p))
    (orthonormal : Observer.LorentzFrame (g p).toBilinForm e 0) (first : e 0 = normal I g t p) :
    ∑ i : Fin 3, h.product.metric.secondForm t p (e i.succ) (e i.succ) = 0 := by
  obtain ⟨⟨s,x⟩,rfl⟩ := h.product.onto p
  let j := NormalLapse.leaf Φ s.val
  have hg : IsRiemannian S (inducedField S I j g) := h.product.slice_metric s.property
  let v (i : Fin 3) := Connection.Level.project S j g x (e i.succ)
  have he (i : Fin 3) : mfderiv S I j x (v i) = e i.succ := by
    apply Connection.Level.project_tangent hg.toSmoothMetric
    rw [show LinearMap.range (mfderiv S I j x).toLinearMap = _ from
      h.product.slab.tangent_eq_ker s x]
    change mvfderiv I t (Φ (s.val,x)) (e i.succ) = 0
    have H : g (Φ (s.val,x)) (e 0) (e i.succ) = 0 :=
      (orthonormal 0 i.succ).trans (if_neg (Ne.symm (Fin.succ_ne_zero i)))
    rw [first,normal,map_smul,smul_apply,smul_eq_mul,h.product.metric.gradient_pairing] at H
    exact (mul_eq_zero.mp H).resolve_left
      (neg_ne_zero.mpr (lapse_pos (h.product.timelike _)).ne')
  have ho (i k) : inducedField S I j g x (v i) (v k) = if i = k then 1 else 0 := by
    rw [inducedField_apply,he,he]
    simpa only [ContinuousLinearMap.toBilinForm_apply,Fin.succ_ne_zero,if_false,
      Fin.succ_inj] using! orthonormal i.succ k.succ
  obtain ⟨c,hc⟩ := Connection.Level.ortho_basis v ho
  have H := h.maximal s x
  rw [trace_ortho _ _ c (by intro i k; rw [hc]; exact ho i k),hc] at H
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) H
  rw [h.product.second_apply s.property,show mfderiv S I (NormalLapse.leaf Φ s.val) x (v i) = _
    from he i]
  rfl

/-- The levels of the clock carry the given charts. -/
theorem levels : Connection.HasLevels I t := by
  rintro _ ⟨p,rfl⟩
  let s : J := ⟨t p,h.product.values p⟩
  exact ⟨X,inferInstance,S,inferInstanceAs (ChartedSpace X (Leaf J t s)),
    inferInstanceAs (IsManifold S ∞ (Leaf J t s)),h.level s⟩

/-- A smooth global adapted orthonormal frame completes the items to a connection setting. -/
def setting (frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace I p))
    (orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0)
    (first : ∀ p, frame p 0 = normal I g t p) (smooth : ∀ i, SmoothField I fun p => frame p i) :
    Connection.Setting I g t where
  dim := h.product.dimension
  atlas := h.product.atlas
  metric := h.product.metric
  orientation := o
  clock := h.product.clock
  timelike := h.product.timelike
  past := h.past
  levels := h.levels
  frame := frame
  orthonormal := orthonormal
  first := first
  smooth := smooth
  maximal p := h.adapted_maximal (frame p) (orthonormal p) (first p)

/-- With any adapted Coulomb frame the items give the reference slab of the definition. -/
theorem reference (C : Connection.Setting I g t) (hC : C.Coulomb) :
    Cartan.ReferenceSlab C J a b Φ :=
  ⟨h.interval,h.width,h.product,h.vacuum,h.lapse_le,h.level,h.complete,hC⟩

/-- The acceleration `a = D_T T` is the slice gradient of `log n`. -/
theorem acceleration (s : J) (x : Leaf J t a) :
    h.product.metric.toSmoothMetric.vectorDerivative (normal I g t) (Φ (s.val,x))
      (normal I g t (Φ (s.val,x))) =
        mfderiv S I (NormalLapse.leaf Φ s.val) x (gradient S (NormalLapse.Product.G I g Φ s.val)
          (fun y => Real.log (lapse I g t (Φ (s.val,y)))) x) := by
  have hn := lapse_pos (h.product.timelike (Φ (s.val,x)))
  have ha := h.product.acceleration s.property x
  have hl := h.product.lapse_smooth s.property
  have hg : gradient S (NormalLapse.Product.G I g Φ s.val)
      (fun y => Real.log (lapse I g t (Φ (s.val,y)))) x = (lapse I g t (Φ (s.val,x)))⁻¹ •
        gradient S (NormalLapse.Product.G I g Φ s.val) (NormalLapse.Product.n I g t Φ s.val) x := by
    have hd : mvfderiv S (fun y => Real.log (lapse I g t (Φ (s.val,y)))) x =
        (lapse I g t (Φ (s.val,x)))⁻¹ • mvfderiv S (NormalLapse.Product.n I g t Φ s.val) x := by
      have hr := (Real.hasDerivAt_log hn.ne').hasFDerivAt.hasMFDerivAt.comp x
        ((hl.mdifferentiable (by simp) x).hasMFDerivAt)
      ext v
      have h : (mvfderiv S (fun y => Real.log (lapse I g t (Φ (s.val,y)))) x v : ℝ) =
          (mvfderiv S (NormalLapse.Product.n I g t Φ s.val) x v : ℝ) *
            (lapse I g t (Φ (s.val,x)))⁻¹ := DFunLike.congr_fun hr.mfderiv v
      exact h.trans (mul_comm _ _)
    rw [gradient,gradient,hd,map_smul]
  have hc : (lapse I g t (Φ (s.val,x)))⁻¹ •
      h.product.metric.toSmoothMetric.vectorDerivative (normal I g t) (Φ (s.val,x))
        (normalVelocity I g t (Φ (s.val,x))) =
      h.product.metric.toSmoothMetric.vectorDerivative (normal I g t) (Φ (s.val,x))
        (normal I g t (Φ (s.val,x))) := by
    rw [normalVelocity,map_smul,smul_smul,inv_mul_cancel₀ hn.ne',one_smul]
  rw [hg,map_smul,← hc]
  exact congrArg (fun v : E => (lapse I g t (Φ (s.val,x)))⁻¹ • v) ha

end Items

end Curvature.Optical.ReferenceCut
