import Curvature.TransportCap.Components
import Curvature.TransportCap.Estimates
import Curvature.TransportCap.Family

/-!
# Cap data

Definition `st:fm139-1:cap-data`. A cap datum is a product with a smooth family of functions, a
radial datum with an angular weight and a Borel spatial vector `w`. In a Borel orthonormal frame
of the slices the caps are the operators of `Cap`, applied to the components. The absolute cap
does not depend on the frame, and the signed caps in two frames are related at every point by the
isometry of the arrays which relates the frames.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.TransportCap

open Angular (Space Sphere ChartPlane σ)
open Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Tensor (ComplexTensor complexComponents complexMetricNorm metricPair metricNorm)

section Length

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] {r s : ℕ}

open Classical in
/-- The Hilbert length of a complex spatial tensor at a point of the slab. -/
def tensorLength (D : NormalSlab J E M) (p : ℝ × M) (T : ComplexTensor E r s) : ℝ :=
  if hp : p.1 ∈ J.carrier then complexMetricNorm (lower D hp) T else 0

variable {D : NormalSlab J E M} {p : ℝ × M}

theorem tensorLength_eq (hp : p.1 ∈ J.carrier) (T : ComplexTensor E r s) :
    tensorLength D p T = complexMetricNorm (lower D hp) T := dif_pos hp

/-- On real tensors the length is the metric length. -/
theorem tensorLength_real (hp : p.1 ∈ J.carrier) (T : Tensor E r s) :
    tensorLength D p (T,0) = metricNorm (lower D hp) T := by
  rw [tensorLength_eq hp,complexMetricNorm]
  refine congrArg Real.sqrt ?_
  change metricPair _ r s T T + metricPair _ r s 0 0 = _
  rw [map_zero,add_zero]

theorem tensor_length [MeasurableSpace M] [MeasurableSpace E] (e : SliceFrame D)
    (hp : p.1 ∈ J.carrier) (T : ComplexTensor E r s) : ‖e.tensor p T‖ = tensorLength D p T :=
  (e.tensor_norm hp T).trans (tensorLength_eq hp T).symm

end Length

variable {S : ℝ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [MeasurableSpace M] [MeasurableSpace E]

/-- The data of Definition `st:fm139-1:cap-data`. -/
structure CapData (S : ℝ) (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [MeasurableSpace M] [MeasurableSpace E] extends Family S E M, Datum where
  K : ℝ
  one_le_K : 1 ≤ K
  w : ℝ × M → Sphere → E
  borel_w : BorelVector (Time.Domain.closedInterval height) toDatum.cap w
  bound_w : ∀ p : ℝ × M, p.1 ∈ Icc 0 S → ∀ θ ∈ toDatum.cap, slab.length p (w p θ) ≤ K * c

namespace CapData

variable (d : CapData S E M) {r s : ℕ} {p : ℝ × M}

/-- A Borel symbol of a fixed complex tensor type on the slab and the cap. -/
def Borel (H : ℝ × M → Sphere → ComplexTensor E r s) : Prop := BorelTensor d.J d.cap H

/-- The absolute cap `𝔄_ν^k[H]`. -/
def absolute (a : ℤ) (k : ℕ) (H : ℝ × M → Sphere → ComplexTensor E r s) (p : ℝ × M) : ℝ≥0∞ :=
  ∫⁻ θ in d.cap, ENNReal.ofReal (d.η θ) * ENNReal.ofReal (d.slab.length p (d.w p θ)) ^ k *
    ENNReal.ofReal (tensorLength d.slab p (H p θ)) * ‖d.F a θ (d.u p θ)‖ₑ ∂σ

variable [IsManifold 𝓘(ℝ,E) ∞ M] [BorelSpace M] [SecondCountableTopology M] [BorelSpace E]
    (e e' : SliceFrame d.slab) {a : ℤ} {k : ℕ}

/-- The caps on the components in a frame. The symbols may have values in any finite-dimensional
complex space, for instance in `ℂ` or in the arrays of the components of a tensor. -/
def operator : Operator (space d.J M) where
  toDatum := d.toDatum
  K := d.K
  one_le_K := d.one_le_K
  u := d.u
  w p θ := e.vector p (d.w p θ)
  borel_A := space_measurable
  borel_u := d.smooth_u.borel
  borel_w := e.vector_borel d.borel_w
  bound_w p hp θ hθ := (e.vector_norm hp.1 _).trans_le (d.bound_w p hp.1 θ hθ)

/-- The coarea inequality holds for the faces of the slab. -/
theorem faces : Faces (d.operator e) d.dV d.face where
  null := d.dV_compl
  coarea θ _ _ hf := d.coarea_le θ hf
  level θ _ s := (d.face_mem s θ).mono fun _ hp => hp.2

/-- The components of a tensor symbol. -/
def array (H : ℝ × M → Sphere → ComplexTensor E r s) (p : ℝ × M) (θ : Sphere) : Array r s :=
  e.tensor p (H p θ)

/-- The components of a Borel symbol are Borel. -/
theorem array_borel {H : ℝ × M → Sphere → ComplexTensor E r s} (hH : d.Borel H) :
    (d.operator e).Borel (d.array e H) := e.tensor_borel hH

variable (a k) in
/-- The components of the signed cap `A_ν^k[H]` in a frame, with `k` vector slots. -/
def signed (H : ℝ × M → Sphere → ComplexTensor E r s) (p : ℝ × M) :
    PiLp 2 fun _ : Fin k → Fin 3 => Array r s := (d.operator e).signed a k (d.array e H) p

variable {H : ℝ × M → Sphere → ComplexTensor E r s}

theorem size_eq (hp : p.1 ∈ Icc 0 S) (θ : Sphere) : (d.operator e).size a k (d.array e H) p θ =
    ENNReal.ofReal (d.η θ) * ENNReal.ofReal (d.slab.length p (d.w p θ)) ^ k *
      ENNReal.ofReal (tensorLength d.slab p (H p θ)) * ‖d.F a θ (d.u p θ)‖ₑ := by
  have h1 : ‖(d.operator e).w p θ‖ₑ = ENNReal.ofReal (d.slab.length p (d.w p θ)) :=
    (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (e.vector_norm hp _))
  have h2 : ‖d.array e H p θ‖ₑ = ENNReal.ofReal (tensorLength d.slab p (H p θ)) :=
    (ofReal_norm _).symm.trans (congrArg ENNReal.ofReal (tensor_length e hp _))
  rw [Operator.size,h1,h2]
  rfl

/-- The absolute cap is the one of the components in any frame. -/
theorem absolute_eq (hp : p.1 ∈ Icc 0 S) :
    (d.operator e).absolute a k (d.array e H) p = d.absolute a k H p :=
  lintegral_congr fun θ => d.size_eq e hp θ

/-- The absolute cap is a Borel function on the slab. -/
theorem absolute_borel (hH : d.Borel H) :
    Measurable ((space d.J M).restrict (d.absolute a k H)) := by
  obtain ⟨e⟩ := exists_frame d.slab
  refine Eq.mp (congrArg Measurable (funext fun p => ?_))
    (Operator.absolute_borel (o := d.operator e) (a := a) (k := k) (d.array_borel e hH))
  exact d.absolute_eq e p.property.1

/-- The signed cap is zero where the absolute cap is infinite. -/
theorem signed_infinite (hp : p.1 ∈ Icc 0 S) (h : d.absolute a k H p = ⊤) :
    d.signed e a k H p = 0 :=
  Operator.signed_infinite ((d.absolute_eq e hp).trans h)

/-- The angular sections are integrable exactly at the points of absolute convergence. -/
theorem integrable_iff (hH : d.Borel H) (hp : p.1 ∈ Icc 0 S) :
    IntegrableOn ((d.operator e).integrand a k (d.array e H) p) d.cap σ ↔
      d.absolute a k H p < ⊤ :=
  (Operator.integrable_iff (o := d.operator e) (d.array_borel e hH) ⟨hp,mem_univ _⟩).trans
    (by rw [d.absolute_eq e hp])

theorem signed_le (hp : p.1 ∈ Icc 0 S) : ‖d.signed e a k H p‖ₑ ≤ d.absolute a k H p :=
  (Operator.signed_le (o := d.operator e) p).trans_eq (d.absolute_eq e hp)

/-- The change of frame for symbols with values in any space, in particular for scalar symbols. An
isometry `T` of the values which may depend on the point relates the two representatives. -/
theorem signed_turn {W W' : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
    (hp : p.1 ∈ Icc 0 S)
    (T : W →ₗᵢ[ℂ] W') {f : ℝ × M → Sphere → W} {g : ℝ × M → Sphere → W'}
    (h : ∀ θ, g p θ = T (f p θ)) : (d.operator e').signed a k g p =
      turn ((e.matrix_columns e' hp).slots k) (values _ T ((d.operator e).signed a k f p)) := by
  let L := (turn ((e.matrix_columns e' hp).slots k)).comp (values (Fin k → Fin 3) T)
  refine Eq.trans ?_ (L.integral_comp_comm ((d.operator e).integrand a k f p))
  refine integral_congr_ae (.of_forall fun θ => ?_)
  change _ • power k (e'.vector p (d.w p θ)) (g p θ) =
    L (_ • power k (e.vector p (d.w p θ)) (f p θ))
  rw [map_smul,h]
  exact congrArg _ (turn_power (e.matrix_columns e' hp) T (e.vector_change e' hp _) _).symm

/-- The signed caps in two frames are related by the change of frame of the arrays at the point.
In particular their lengths agree. -/
theorem signed_change (hp : p.1 ∈ Icc 0 S) :
    d.signed e' a k H p = e.change e' hp k r s (d.signed e a k H p) := by
  have h (θ : Sphere) : d.array e' H p θ = turn (e.tensor_columns e' hp r s) (d.array e H p θ) :=
    e.tensor_change e' hp (H p θ)
  have h1 := d.signed_turn e e' (a := a) (k := k) hp (turn (e.tensor_columns e' hp r s))
    (f := d.array e H) (g := d.array e' H) h
  rw [signed,signed,h1]
  rfl

theorem signed_norm (hp : p.1 ∈ Icc 0 S) : ‖d.signed e' a k H p‖ = ‖d.signed e a k H p‖ := by
  rw [d.signed_change e e' hp,LinearIsometry.norm_map]

/-- An equality of signed caps does not depend on the frame. -/
theorem same_change {G : ℝ × M → Sphere → ComplexTensor E r s}
    (h : d.Same (d.signed e a k H) (d.signed e a k G)) :
    d.Same (d.signed e' a k H) (d.signed e' a k G) := by
  have hm : ∀ᵐ p ∂d.dV, p ∈ space d.J M := mem_ae_iff.mpr d.dV_compl
  filter_upwards [h,hm] with p hp hs
  rw [d.signed_change e e' hs.1,d.signed_change e e' hs.1,hp]

end CapData

end Curvature.TransportCap
