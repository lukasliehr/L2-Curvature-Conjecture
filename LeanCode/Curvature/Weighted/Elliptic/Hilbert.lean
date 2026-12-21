import Curvature.Weighted.Elliptic.Arrays
import Curvature.Weighted.Elliptic.Complete

/-!
# Scalar atlas Hilbert spaces

`st:fd016-1:ae-hilbert` with the precise class characterization in
`st:weighted-elliptic-b:AE-class`. The construction is simultaneous
for all three integer orders. The underlying real Hilbert space uses
only the atlas. Any smooth metric can measure equality of its elements.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}

namespace CoreAtlas
variable (A : CoreAtlas M) {s : ℕ} {δ : ℝ} {u v : A.Space s δ} {f : M → ℝ}

theorem mem_repr (hs : s ≤ 2) (u : A.Space s δ) : A.MemScalar s δ (A.repr u) := by
  refine ⟨A.local_of_pieces hs fun q => (A.read_local u.val q).congr ?_,?_⟩
  · exact ae_restrict_of_ae (A.compatible_piece u q)
  · rw [← A.norm_eq u]
    exact enorm_lt_top

variable [MeasurableSpace M] [BorelSpace M]

theorem space_ext (h : A.repr u =ᵐ[Harmonic.volumeMeasure hg] A.repr v) : u = v :=
  Subtype.ext (A.read_ext fun q => (A.compatible_piece u q).trans
    ((A.scalarPiece_congr q h).trans (A.compatible_piece v q).symm))

theorem repr_unique (hg : IsRiemannian I g) (u : A.Space s δ)
    (h : ∀ q, A.read u.val q =ᵐ[volume] A.scalarPiece f q) :
    A.repr u =ᵐ[Harmonic.volumeMeasure hg] f := by
  refine Hilbert.ManifoldEnergy.ae_of_charts hg fun c hc => ?_
  have he := A.assemble_chart_ae hc h
  rw [A.assemble_scalarPiece] at he
  exact he

theorem norm_eq_of_ae (hg : IsRiemannian I g) (u : A.Space s δ)
    (hf : A.repr u =ᵐ[Harmonic.volumeMeasure hg] f) : ‖u‖ₑ = A.scalarNorm s δ f :=
  A.read_norm_of_ae u.val fun q => (A.compatible_piece u q).trans (A.scalarPiece_congr q hf)

theorem repr_add (hg : IsRiemannian I g) (u v : A.Space s δ) :
    A.repr (u+v) =ᵐ[Harmonic.volumeMeasure hg] A.repr u + A.repr v := by
  refine A.repr_unique hg _ fun q => ?_
  rw [A.scalarPiece_add]
  exact (A.read_add u.val v.val q).trans ((A.compatible_piece u q).add (A.compatible_piece v q))

theorem repr_smul (hg : IsRiemannian I g) (t : ℝ) (u : A.Space s δ) :
    A.repr (t • u) =ᵐ[Harmonic.volumeMeasure hg] t • A.repr u := by
  refine A.repr_unique hg _ fun q => ?_
  rw [A.scalarPiece_smul]
  apply (A.read_smul t u.val q).trans
  filter_upwards [A.compatible_piece u q] with x hx using congrArg (t • ·) hx

theorem repr_zero (hg : IsRiemannian I g) (s : ℕ) (δ : ℝ) :
    A.repr (0 : A.Space s δ) =ᵐ[Harmonic.volumeMeasure hg] 0 := by
  simpa only [zero_smul] using A.repr_smul hg 0 (0 : A.Space s δ)

theorem exists_repr (hg : IsRiemannian I g) (hs : s ≤ 2) :
    A.MemScalar s δ f ↔ ∃ u : A.Space s δ, A.repr u =ᵐ[Harmonic.volumeMeasure hg] f := by
  constructor
  · rintro ⟨hu,hn⟩
    obtain ⟨z,hz⟩ := A.exists_frame (A.scalarPiece_local hu) hn
    have hc : z ∈ A.compatible s δ := (A.normalized _).mpr ⟨f,hz⟩
    exact ⟨⟨z,hc⟩,A.repr_unique hg _ hz⟩
  rintro ⟨u,hu⟩
  exact ⟨(A.mem_repr hs u).1.congr hu,(A.norm_eq_of_ae hg u hu).symm.trans_lt enorm_lt_top⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
