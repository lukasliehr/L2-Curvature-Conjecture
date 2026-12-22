import Curvature.Dispersive.Rays.Fields
import Curvature.Geometry.LapseEquation.Leaf
import Curvature.Geometry.ThreeCurvature
import Curvature.Hypersurface.Frames
import Curvature.Optical.Negative.Phase

/-!
# The transported datum on the open time interior

Definition `st:fd152-3:fields`, its last paragraph. On the open interval `Tv = -b⁻¹ < 0` and
`|d_xv| = b⁻¹`, so `v` is a null phase with negative normal derivative, and its optical fields are
the ones of the slab. The values at the caps are the continuous restrictions of the same local
formulas.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped Curvature.Optical.Slab ContDiff Manifold Topology
noncomputable section

namespace Curvature.Dispersive.Rays

open Angular (Space Sphere)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab Optical.PhaseSlab
open Optical.NormalData (Event Sign)
open Chart (traceL_eq_sum)

section General

variable {J : Time.Domain} {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The mean curvature of a leaf of the open product is that of the slab. -/
theorem ambient_mean (D : NormalSlab J E M) (q : times J × M) :
    D.ambient.H q = D.mean (slabPoint q) := by
  obtain ⟨t,x⟩ := q
  have ht : (t:ℝ) ∈ J.carrier := interior_subset t.2
  obtain ⟨b,hb⟩ := (D.riemannian t ht).frame_three x D.dimension
  have hb' : Observer.OrthoFrame (inducedField 𝓘(ℝ,E) 𝓘(ℝ,ℝ × E) (fun x : M => (t,x))
      D.ambient.metric x).toBilinForm b := by
    rw [D.ambient.leaf_metric]
    exact hb
  have h₁ : D.ambient.H (t,x) = ∑ i, (D.ambient.embedded t).form x (b i) (b i) :=
    (D.ambient.embedded t).mean_eq_sum b hb'
  have h₂ : D.mean (t,x) = ∑ i, D.k (t,x) (b i) (b i) := by
    rw [NormalSlab.mean,traceL_eq_sum (E := E) _ (b : Basis Spatial ℝ E)]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (hb.coord _ i).symm.trans ?_
    exact DFunLike.congr_fun ((slice_invertible (D := D) (p := (t,x)) ht).self_apply_inverse _) _
  rw [h₁]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h₂.symm
  rw [← D.ambient.second_eq]
  exact D.ambient_second t x _ _

variable {I : Opens ℝ} {a : NormalFoliation.Data (E := E) I M} {O : Set (I × M)}

/-- A phase with positive normal derivative gives the reversed one with negative derivative. -/
def reverse (P : Optical.Phase a O) (hd : finrank ℝ E = 3) (hv : a.smooth.Vacuum)
    (hm : ∀ p, a.H p = 0) : Negative a O where
  dimension := hd
  vacuum := hv
  maximal := hm
  isOpen := P.isOpen
  U := -P.u
  smooth := P.smooth.neg
  null p hp := by
    have h : gradient 𝓘(ℝ,ℝ × E) a.metric (-P.u) p = -gradient 𝓘(ℝ,ℝ × E) a.metric P.u p := by
      rw [gradient,mvfderiv_neg,map_neg]
      rfl
    rw [h,map_neg,map_neg,neg_apply,neg_neg]
    exact P.null p hp
  negative p hp := by
    rw [act,mvfderiv_neg,neg_apply]
    exact neg_neg_of_pos (P.positive p hp)

theorem reverse_phase (P : Optical.Phase a O) (hd : finrank ℝ E = 3) (hv : a.smooth.Vacuum)
    (hm : ∀ p, a.H p = 0) : (reverse P hd hv hm).phase = P := by
  cases P
  simp only [reverse,Negative.phase,neg_neg]

end General

namespace TransportedDatum

variable {S : ℝ} (D : TransportedDatum S) (o : D.slab.Oriented) (σ : Sign) (θ : Sphere)

/-- On the open interval the phase `v` satisfies the null equation and has negative normal
derivative. -/
def interior : Negative D.slab.ambient (univ : Set (times _ × Space)) :=
  reverse ((D.phase σ).onOpen (mem_univ θ)) D.slab.dimension D.vacuum fun q =>
    (ambient_mean D.slab q).trans (D.maximal _ (interior_subset q.1.2))

theorem interior_U (q) : (D.interior σ θ).U q = D.v σ (slabPoint q) θ := neg_neg _

theorem interior_phase : (D.interior σ θ).phase = (D.phase σ).onOpen (mem_univ θ) :=
  reverse_phase _ _ _ _

/-- The optical fields of `v` on the interior are the fields of the slab. -/
theorem interior_fields (q : times (Time.Domain.closedInterval D.pos) × Space) :
    (D.interior σ θ).b q = D.b σ (slabPoint q) θ ∧
      (D.interior σ θ).V q = (0,D.V σ (slabPoint q) θ) ∧
      (D.interior σ θ).L q = (D.phase σ).L (slabPoint q) θ ∧
      (D.interior σ θ).B q = (D.phase σ).B (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ Icc 0 S := interior_subset (slabPoint_interior q)
  simp only [Negative.b,Negative.V,Negative.L,Negative.B,D.interior_phase σ θ]
  exact ⟨((D.phase σ).onOpen_b _ q).trans (D.phase_b hp),
    ((D.phase σ).onOpen_N _ q).trans (D.phase_N hp),(D.phase σ).onOpen_L _ q,
    (D.phase σ).onOpen_Lbar _ q⟩

/-- The Cartesian entries of all fields are continuous up to the caps. -/
theorem continuous_entries : ∀ f ∈ D.fields o σ, ∀ I : Fin f.1 → Fin 3,
    ContinuousOn (fun q : Event × Sphere => f.2 q.1 q.2 (axis ∘ I))
      ((Icc 0 S ×ˢ univ) ×ˢ univ) := fun f hf I =>
  joint_continuousOn (D.smooth_entries o σ f hf I)

theorem continuous_riemann (I : Fin 4 → Fin 4) :
    ContinuousOn (fun p => D.riemann p I) (Icc 0 S ×ˢ univ) := fun p hp => by
  obtain ⟨θ,hθ⟩ := (NormedSpace.sphere_nonempty (x := (0:Space)) (r := 1)).mpr zero_le_one
  let θ : Sphere := ⟨θ,hθ⟩
  have h := joint_continuousOn (D.smooth_riemann ⟨1,Or.inr rfl⟩ I) (p,θ) ⟨hp,mem_univ _⟩
  exact h.comp (f := fun p : Event => (p,θ)) (by fun_prop) fun q hq => ⟨hq,mem_univ _⟩

/-- The Cartesian lengths of the tuples are continuous up to the caps. -/
theorem continuous_length {F : Fields} (hF : F ⊆ D.fields o σ) :
    ContinuousOn (fun q : Event × Sphere => F.cartesian q.1 q.2) ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
  induction F with
  | nil => exact continuousOn_const
  | cons f F ih =>
    have h₁ : ContinuousOn (fun q : Event × Sphere => frameLength axis (f.2 q.1 q.2))
        ((Icc 0 S ×ˢ univ) ×ˢ univ) := by
      simp only [frameLength_eq]
      exact (continuousOn_finsetSum _ fun I _ =>
        (D.continuous_entries o σ f (hF List.mem_cons_self) I).pow 2).sqrt
    have h₂ := h₁.add (ih fun g hg => hF (List.mem_cons_of_mem _ hg))
    exact h₂.congr fun q _ => List.sum_cons

end TransportedDatum
end Curvature.Dispersive.Rays
