import Curvature.Optical.AngularGeometry.PhaseAmbient
import Curvature.Optical.PhaseSlab.Regular
import Curvature.Optical.PhaseSlab.Screen

/-!
# Smoothness of the expansion

For `st:fm115-1:cut-weight-inputs`. The expansion `τ = tr_γ χ` of a smooth phase is smooth in the
point and the angle up to the included endpoints. On the open time interior it is the expansion of
the optical function `u_ω`.
-/

open Module Set Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.PhaseSlab

open AngularGeometry AngularGeometry.NormalSlab
open Chart (Form)
open ClosedData (coords)
open scoped NormalFoliation

variable {J : Time.Domain} {E M G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace A] [ChartedSpace G A]
    [IsManifold 𝓘(ℝ,G) ∞ A] {D : NormalSlab J E M} {O : Set A} (P : PositivePhase D G O)

/-- The expansion is smooth in the point and the angle, up to the included endpoints. -/
theorem joint_tau : P.JointFunction (tau P) := fun χ hχ ψ hψ => by
  letI := FiniteDimensional.complete ℝ (ℝ × E)
  have hs : (P.optics hχ hψ).Smooth fun q =>
      AngularGeometry.trace ((P.optics hχ hψ).g q.1) ((P.optics hχ hψ).jet q).chi := by
    refine ContDiffOn.sum fun a _ => ?_
    exact (LocalOptics.smooth_chi.clm_apply contDiffOn_const).clm_apply
      ((Patch.Smooth.lift (P.optics hχ hψ).toLocalMetric.smooth_inverse).clm_apply contDiffOn_const)
  refine hs.congr fun q hq => ?_
  obtain ⟨p,θ,hp,hx,hθ,rfl⟩ := P.of_chart hq
  rw [PositivePhase.functionIn,PositivePhase.base_coords hx,ψ.left_inv hθ.1]
  obtain ⟨e,he⟩ := exists_frame P hp hθ.2
  have hr := P.jet_chart hχ hψ hp hx hθ
  have hl := LocalOptics.laws (P.mem_optics hχ hψ hp hx hθ)
  rw [he.tau hp hθ.2]
  refine Eq.symm ((trace_eq hl.invertible hl.symm (Q := ((P.optics hχ hψ).jet _).proj)
    (e := fun B => frame χ p (e B)) (fun X => ?_) hl.chi_proj_left).trans ?_)
  · rw [← frame_inverse (p := p) hχ hx X,← hr.proj]
    refine (congrArg (frame χ p) (he.proj hp hθ.2 _)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [map_smul]
    exact congrArg (· • frame χ p (e B)) (hr.g _ _)
  · exact Finset.sum_congr rfl fun B _ => (hr.chi _ _).symm

/-- On the open time interior this is the expansion of the optical function `u_ω`. -/
theorem onOpen_tau {θ : A} (hθ : θ ∈ O) (q : times J × M) :
    (P.onOpen hθ).tau q = tau P (slabPoint q) θ := by
  have hp : (slabPoint q).1 ∈ J.carrier := interior_subset (slabPoint_interior q)
  have hl := P.laws hp hθ
  letI := tangent_finite 𝓘(ℝ,ℝ × E) q
  have hv := (P.onOpen hθ).screen.validAt (mem_univ q)
  obtain ⟨b,hb⟩ := hv.ortho
  refine ((P.onOpen hθ).screen_sums (mem_univ q) hb).1.trans (Eq.symm ?_)
  refine (trace_eq hl.invertible hl.symm (Q := P.proj (slabPoint q) θ)
    (e := fun i => (b i).val) (fun X => ?_) hl.chi_proj_left).trans ?_
  · rw [← P.onOpen_proj hθ q X]
    let v : ((P.onOpen hθ).screen.fibre q).plane := ⟨_,hv.proj_mem X⟩
    have he (i) : b.repr v i = D.metric (slabPoint q) X (b i).val :=
      (hb.coord v i).symm.trans ((((P.onOpen hθ).screen.fibre q).proj_pair X (b i)).trans
        (D.ambient_metric q _ _))
    have hs := congrArg ((P.onOpen hθ).screen.fibre q).plane.subtype (b.sum_repr v)
    simp only [map_sum,map_smul,he] at hs
    exact hs.symm
  · exact Finset.sum_congr rfl fun i _ => (P.onOpen_chi hθ q _ _).symm

end Curvature.Optical.PhaseSlab
