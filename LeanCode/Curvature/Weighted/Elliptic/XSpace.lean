import Curvature.Weighted.Elliptic.XGraph
import Curvature.Weighted.Elliptic.Hilbert

/-!
# The Jacobi domain with shifted weight

`st:a3-jacobi:weaker`. Identify the closed graph with exactly the
stated function classes, and include the central domain into each
weaker space without increasing the norm.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
set_option synthInstance.maxHeartbeats 300000
namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {δ γ : ℝ} {f : M → ℝ}

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cache the normed-space instance before elaborating maps between two weights. -/
instance xNormedSpace : NormedSpace ℝ (A.XSpace δ) :=
  Submodule.normedSpace (𝕜 := ℝ) (A.xGraph δ)

theorem scalarNorm_mono (h : δ ≤ γ) (s : ℕ) (f : M → ℝ) :
    A.scalarNorm s γ f ≤ A.scalarNorm s δ f := by
  apply le_of_sq_eNorm
  rw [scalarNorm,scalarNorm,A.partitionNorm_sq,A.partitionNorm_sq,
    A.partitionSq_eq,A.partitionSq_eq]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) le_rfl
  rw [← weightedNorm_sq,← weightedNorm_sq]
  exact pow_le_pow_left₀ zero_le (weightedNorm_mono_weight h _ _ _) _

theorem xNorm_mono (h : δ ≤ γ) (f : M → ℝ) : A.xNorm γ f ≤ A.xNorm δ f :=
  add_le_add (A.scalarNorm_mono h 2 f) le_rfl

theorem memX_mono (h : δ ≤ γ) (hf : A.MemX δ f) : A.MemX γ f :=
  ⟨⟨hf.1.1,(A.scalarNorm_mono h _ f).trans_lt hf.1.2⟩,hf.2⟩

theorem memX_repr (u : A.XSpace δ) : A.MemX δ (A.reprX u) := by
  refine ⟨A.mem_repr le_rfl _,ENNReal.sum_lt_top.mpr fun q _ => ?_⟩
  rw [← eLpNorm_congr_ae (A.x_eq u q)]
  exact (Lp.memLp _).2

variable [MeasurableSpace M] [BorelSpace M]

theorem xSpace_ext {u v : A.XSpace δ}
    (h : A.reprX u =ᵐ[Harmonic.volumeMeasure hg] A.reprX v) : u = v := by
  have he : u.val.fst = v.val.fst := A.space_ext h
  refine Subtype.ext ((WithLp.equiv 1 _).injective (Prod.ext he (PiLp.ext fun q => Lp.ext ?_)))
  exact (u.property q).trans (by rw [he]; exact (v.property q).symm)

theorem reprX_add (hg : IsRiemannian I g) (u v : A.XSpace δ) :
    A.reprX (u+v) =ᵐ[Harmonic.volumeMeasure hg] A.reprX u + A.reprX v :=
  A.repr_add hg _ _

set_option maxHeartbeats 450000 in
theorem reprX_smul (hg : IsRiemannian I g) (t : ℝ) (u : A.XSpace δ) :
    A.reprX (t • u) =ᵐ[Harmonic.volumeMeasure hg] t • A.reprX u :=
  A.repr_smul hg _ _

theorem x_eq_of_ae (hg : IsRiemannian I g) (u : A.XSpace δ)
    (hu : A.reprX u =ᵐ[Harmonic.volumeMeasure hg] f) (q : A.Index) :
    ⇑(u.val.snd q) =ᵐ[volume] hessian ⊤ (A.scalarPiece f q) :=
  (A.x_eq u q).trans (hessian_congr (A.scalarPiece_local (A.memX_repr u).1.1 q)
    (A.scalarPiece_congr q hu))

theorem xNorm_eq_of_ae (hg : IsRiemannian I g) (u : A.XSpace δ)
    (hu : A.reprX u =ᵐ[Harmonic.volumeMeasure hg] f) :
    ‖u‖ₑ = A.xNorm δ f := by
  rw [A.x_size,A.norm_eq_of_ae hg u.val.fst hu]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun q _ =>
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (A.x_eq_of_ae hg u hu q)))

theorem exists_reprX (hg : IsRiemannian I g) :
    A.MemX δ f ↔ ∃ u : A.XSpace δ, A.reprX u =ᵐ[Harmonic.volumeMeasure hg] f := by
  constructor
  · rintro ⟨hf,h4⟩
    obtain ⟨u,hu⟩ := (A.exists_repr hg le_rfl).mp hf
    have hm (q) : MemLp (hessian ⊤ (A.scalarPiece f q)) 4 volume := by
      have hh := (A.scalarPiece_local hf.1 q).hessian_local.aestronglyMeasurable
      rw [vol_top] at hh
      exact ⟨hh,ENNReal.sum_lt_top.mp h4 q (Finset.mem_univ _)⟩
    let z : A.XTuple δ := WithLp.toLp 1 (u,WithLp.toLp 1 fun q => (hm q).toLp _)
    have hz : z ∈ A.xGraph δ := fun q =>
      (hm q).coeFn_toLp.trans
        ((A.second_ae u q).trans (hessian_congr (A.scalarPiece_local (A.mem_repr le_rfl u).1 q)
          (A.scalarPiece_congr q hu))).symm
    exact ⟨⟨z,hz⟩,hu⟩
  rintro ⟨u,hu⟩
  refine ⟨(A.exists_repr hg le_rfl).mpr ⟨u.val.fst,hu⟩,ENNReal.sum_lt_top.mpr ?_⟩
  intro q _
  rw [← eLpNorm_congr_ae (A.x_eq_of_ae hg u hu q)]
  exact (Lp.memLp _).2

end CoreAtlas
end Curvature.Weighted.Elliptic
