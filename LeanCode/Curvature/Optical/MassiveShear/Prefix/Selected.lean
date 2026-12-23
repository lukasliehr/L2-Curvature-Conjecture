import Curvature.Optical.Bootstrap.Sharp.Threshold
import Curvature.Optical.Buffer.Angular.Prefix
import Curvature.Optical.MassiveShear.Prefix.Exterior
import Curvature.Optical.MassiveShear.Prefix.FaceOf

/-!
# The faces of the angular prefix

For Theorem `st:fd115-2:massive`. The sharp prefix contains for each angle a branch of the phase
`u₋` with the graph charts of its levels and the parallel frames which start from the positive root
frame. Its closed data carry the phase of the buffer, since both have the lapse, the metric and the
phase of the broad record. So each level of the buffer phase is a face in the sense of
`st:a19-massive-shear:setting`, with the chart and the frame of the sharp prefix. The orientation
of the geometry is the common orientation of the branches.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology MatrixOrder
noncomputable section

namespace Curvature.Optical.MassiveShear.Prefix

open Angular (Sphere Space)
open Bootstrap (SmallFace threshold)
open Bootstrap.SharpEstimate (select)
open Buffer (AngularChoices AngularPrefix BufferSlab)
open NormalData (minus)

section Orientation

variable {S Λ : ℝ} (B : BufferSlab S Λ) {d : ClosedData 0 S Space Space}

/-- An orientation of closed data on the whole slab is an orientation of the buffer slab. -/
def orient (o : d.Oriented) (hf : ∀ p : ℝ × Space, p.1 ∈ Icc 0 S → p ∈ d.domain) :
    B.slab.Oriented where
  basis := o.basis
  fibre := o.fibre
  local_positive p hp := by
    have hs : Icc 0 S ×ˢ (univ : Set Space) ⊆ d.domain := fun q hq => hf q hq.1
    obtain ⟨χ,hχ,h⟩ := o.local_positive p (hf p hp)
    have h' := h.filter_mono (nhdsWithin_mono p hs)
    exact ⟨χ,hχ,(h'.self_of_nhdsWithin ⟨hp,mem_univ _⟩).1,h'⟩

end Orientation

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p₀ : Initial.Annulus.Parameters A} {P : AngularChoices p₀} {S h η : ℝ}
    (D : AngularPrefix P S h η)

/-- The branch of the sharp prefix for the phase `u₋`. -/
def branch (θ : Sphere) : Bootstrap.Branch P.Ks S minus θ :=
  (D.sharp.positive D.time.1).branch minus θ

theorem branch_domain (θ : Sphere) (p : ℝ × Space) (hp : p.1 ∈ Icc 0 S) :
    p ∈ (branch D θ).d.domain := (branch D θ).domain ⟨hp,mem_univ _⟩

/-- A fixed direction. -/
def pole : Sphere := ⟨EuclideanSpace.single 0 1,by simp⟩

/-- The geometry of the buffer with the orientation of the sharp prefix. -/
def base : Geometry S := geometry D.buffer.toBufferSlab
  (orient D.buffer.toBufferSlab (branch D pole).o (branch_domain D pole))

/-- The closed data of the sharp prefix carry the phase of the buffer. -/
theorem realizes (θ : Sphere) : Realizes (branch D θ).d (base D) θ where
  full p hp := (branch D θ).full ⟨hp,mem_univ _⟩
  lapse p hp := (D.sharpLapse minus θ p.1 hp p.2).trans (D.product.lapse p hp)
  slices t ht := funext fun x =>
    (D.sharpMetric minus θ t ht x).trans (congrFun (D.product.slices t ht) x)
  phase p hp := by
    have h₁ := (D.sharpPhase minus θ p.1 hp p.2).trans (D.phases p.1 hp p.2 θ).1
    have h₂ := (branch D θ).signed p
    rw [show (branch D θ).u p = D.buffer.u (p.1,p.2,θ) from h₁] at h₂
    exact h₂.symm.trans (neg_one_mul _)

/-- The face of the sharp prefix on the level `u₋ = v`. -/
def selected (hl : h + η ≤ threshold P.Ks) (v : ℝ) (θ : Sphere) :
    SmallFace P.cutoff P.profiles P.Ks h η S :=
  select D.sharp D.time.1 D.size.1 minus θ (-v) hl

variable (hl : h + η ≤ threshold P.Ks) (v : ℝ) (θ : Sphere)

theorem carries : Carries (selected D hl v θ).setting (base D) v θ where
  data := realizes D θ
  label := rfl
  orientation p hp := (D.sharp.positive D.time.1).orientation minus θ minus pole p ⟨hp,mem_univ _⟩
  initial y := by
    rw [(selected D hl v θ).initial y]
    exact (Bootstrap.Root.transition _ y).trans (Bootstrap.Root.matrix_eq _ y)

/-- The faces of the massive shear setting from the sharp prefix. -/
def prefixFace : Face (base D) v θ := (carries D hl v θ).face

end Curvature.Optical.MassiveShear.Prefix
