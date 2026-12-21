import Curvature.Weighted.Elliptic.Fourier
import Curvature.Weighted.Elliptic.Gluing
import Curvature.Weighted.Classes
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Scalar atlas classes as compatible tuples

For `st:fd016-1:ae-hilbert`, keep the end and core inner products in
their original Hilbert spaces. Chart compatibility is imposed only
on the underlying real function classes.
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
variable (A : CoreAtlas M) {s : ℕ} {δ : ℝ}

abbrev FrameSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℕ) (δ : ℝ) :=
  WithLp 2 (PiLp 2 (fun _ : Fin A.ne => Hs ℝ E ⊤ s δ) ×
    PiLp 2 (fun _ : Fin A.nc => Core s E))

abbrev Frames (s : ℕ) (δ : ℝ) := A.FrameSpace ℝ s δ

section Arrays
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def read (z : A.FrameSpace E s δ) : A.Index → X → E :=
  Sum.elim (fun i => Hs.repr (z.fst i)) (fun j => ⇑(Core.value (z.snd j)))

theorem read_ext {z w : A.FrameSpace E s δ} (he : ∀ q, A.read z q =ᵐ[volume] A.read w q) :
    z = w := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact PiLp.ext fun i => Hs.ext (by rw [vol_top]; exact he (.inl i))
  · exact PiLp.ext fun j => Sobolev.Hs.realPhysical_injective (Nat.cast_nonneg s)
      (Lp.ext (he (.inr j)))

theorem read_local (z : A.FrameSpace E s δ) (q : A.Index) : LocalSobolev ⊤ s (A.read z q) := by
  cases q with
  | inl i => exact Hs.localSobolev (z.fst i)
  | inr j => exact Core.localSobolev (z.snd j)

theorem read_add (z w : A.FrameSpace E s δ) (q : A.Index) :
    A.read (z+w) q =ᵐ[volume] A.read z q + A.read w q := by
  cases q with
  | inl i =>
    rw [← vol_top]
    exact Hs.repr_add (z.fst i) (w.fst i)
  | inr j =>
    change ⇑(Core.value (z.snd j + w.snd j)) =ᵐ[volume] _
    rw [Core.value,map_add]
    exact Lp.coeFn_add _ _

theorem read_smul (t : ℝ) (z : A.FrameSpace E s δ) (q : A.Index) :
    A.read (t • z) q =ᵐ[volume] t • A.read z q := by
  cases q with
  | inl i =>
    rw [← vol_top]
    exact Hs.repr_smul t (z.fst i)
  | inr j =>
    change ⇑(Core.value (t • z.snd j)) =ᵐ[volume] _
    rw [Core.value,map_smul]
    exact Lp.coeFn_smul _ _

theorem read_zero (q : A.Index) : A.read (0 : A.FrameSpace E s δ) q =ᵐ[volume] 0 := by
  simpa only [zero_smul] using A.read_smul 0 (0 : A.FrameSpace E s δ) q

theorem read_norm (z : A.FrameSpace E s δ) :
    ENNReal.ofReal (‖z‖ ^ 2) = A.partitionSq s δ (A.read z) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [A.partitionSq_eq,WithLp.prod_norm_sq_eq_of_L2,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => Hs.norm_sq (z.fst i))
    (Finset.sum_congr rfl fun j _ => Core.norm_sq (z.snd j))

theorem pieceSq_congr {f g : X → E} (q : A.Index)
    (hf : LocalSobolev ⊤ s f) (he : f =ᵐ[volume] g) :
    A.pieceSq s δ q f = A.pieceSq s δ q g := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  cases q with
  | inl i =>
    change normSq ⊤ s δ f = normSq ⊤ s δ g
    rw [← weightedNorm_sq,← weightedNorm_sq,hf.norm_congr (by rwa [vol_top] : f =ᵐ[vol ⊤] g)]
  | inr j => exact core_ae hf he

theorem read_norm_of_ae (z : A.FrameSpace E s δ) {f : A.Index → X → E}
    (h : ∀ q, A.read z q =ᵐ[volume] f q) : ‖z‖ₑ = A.partitionNorm s δ f := by
  have hn : ENNReal.ofReal (‖z‖ ^ 2) = A.partitionSq s δ f :=
    (A.read_norm z).trans (Finset.sum_congr rfl fun q _ =>
      A.pieceSq_congr q (A.read_local z q) (h q))
  rw [partitionNorm,← hn,ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.rpow_two,one_div,ENNReal.rpow_rpow_inv two_ne_zero,ofReal_norm]

theorem exists_frame {f : A.Index → X → E}
    (hf : ∀ q, LocalSobolev ⊤ s (f q)) (hn : A.partitionNorm s δ f < ⊤) :
    ∃ z : A.FrameSpace E s δ, ∀ q, A.read z q =ᵐ[volume] f q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [partitionNorm,ENNReal.rpow_lt_top_iff_of_pos (by positivity),partitionSq,
    ENNReal.sum_lt_top] at hn
  have he (i : Fin A.ne) : MemWeighted ⊤ s δ (f (.inl i)) := by
    refine ⟨hf _,?_⟩
    rw [weightedNorm,ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
    exact hn (.inl i) (Finset.mem_univ _)
  have hcore (j : Fin A.nc) :
      ∃ u : Core s E, ⇑(Core.value u) =ᵐ[volume] f (.inr j) :=
    Core.exists_iff.mp ⟨hf _,hn (.inr j) (Finset.mem_univ _)⟩
  choose v hv using hcore
  refine ⟨WithLp.toLp 2 (WithLp.toLp 2 fun i => (he i).toHs ℝ,WithLp.toLp 2 v),?_⟩
  rintro (i|j)
  · rw [← vol_top]
    exact (he i).repr_toHs ℝ
  · exact hv j

end Arrays

def compatible (s : ℕ) (δ : ℝ) : Submodule ℝ (A.Frames s δ) where
  carrier := {z | ∀ q, A.read z q =ᵐ[volume] A.scalarPiece (A.assemble (A.read z)) q}
  zero_mem' := by
    refine (A.normalized _).mpr ⟨0,fun q => ?_⟩
    rw [A.scalarPiece_zero]
    exact A.read_zero q
  add_mem' := by
    intro z w hz hw
    obtain ⟨f,hf⟩ := (A.normalized _).mp hz
    obtain ⟨g,hg⟩ := (A.normalized _).mp hw
    refine (A.normalized _).mpr ⟨f+g,fun q => ?_⟩
    rw [A.scalarPiece_add]
    exact (A.read_add z w q).trans ((hf q).add (hg q))
  smul_mem' := by
    intro t z hz
    obtain ⟨f,hf⟩ := (A.normalized _).mp hz
    refine (A.normalized _).mpr ⟨t • f,fun q => ?_⟩
    rw [A.scalarPiece_smul]
    apply (A.read_smul t z q).trans
    filter_upwards [hf q] with x hx using congrArg (t • ·) hx

abbrev Space (s : ℕ) (δ : ℝ) := ↥(A.compatible s δ)

def repr (u : A.Space s δ) := A.assemble (A.read u.val)

theorem compatible_piece (u : A.Space s δ) (q : A.Index) :
    A.read u.val q =ᵐ[volume] A.scalarPiece (A.repr u) q := u.property q

theorem norm_eq (u : A.Space s δ) : ‖u‖ₑ = A.scalarNorm s δ (A.repr u) :=
  A.read_norm_of_ae u.val (A.compatible_piece u)

end CoreAtlas
end Curvature.Weighted.Elliptic
