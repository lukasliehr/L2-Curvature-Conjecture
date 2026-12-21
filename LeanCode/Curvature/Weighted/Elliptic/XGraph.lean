import Curvature.Weighted.Elliptic.Complete
import Curvature.Weighted.Elliptic.SourceSpace.Graph

/-!
# The closed graph of the partition Hessians

For `st:a3-jacobi:weaker`, equip the value and the finitely many
ordered Hessians with the sum norm. For each chart the limit is
identified one entry at a time by the common partial subsequence.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
open Sobolev Mixed

abbrev Hessian := Gradient 3 (Gradient 3 ℝ)

def secondIndex (i j : Fin 3) : JetIndex 2 :=
  ⟨unitIndex i + unitIndex j,mem_indices.mpr (by simp)⟩

theorem hessian_congr {f g : X → ℝ} (hf : LocalSobolev ⊤ 2 f) (he : f =ᵐ[volume] g) :
    hessian ⊤ f =ᵐ[volume] hessian ⊤ g := by
  rw [← vol_top] at he ⊢
  have hd (i j) := hf.derivative_congr he (secondIndex i j)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hd i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

set_option synthInstance.maxHeartbeats 80000
namespace CoreAtlas
variable (A : CoreAtlas M) {δ : ℝ}

abbrev XTuple (δ : ℝ) :=
  WithLp 1 (A.Space 2 δ × PiLp 1 (fun _ : A.Index => Lp Hessian 4 (volume : Measure X)))

def second (u : A.Space 2 δ) (q : A.Index) : X → Hessian := hessian ⊤ (A.read u.val q)

theorem second_ae (u : A.Space 2 δ) (q : A.Index) :
    A.second u q =ᵐ[volume] hessian ⊤ (A.scalarPiece (A.repr u) q) :=
  hessian_congr (A.read_local u.val q) (A.compatible_piece u q)

theorem second_add (u v : A.Space 2 δ) (q : A.Index) :
    A.second (u+v) q =ᵐ[volume] A.second u q + A.second v q := by
  have hh (i j : Fin 3) :=
    HasWeakDeriv.eq_of_source ((A.read_local (u+v).val q).weak (secondIndex i j))
      (HasWeakDeriv.add ((A.read_local u.val q).weak (secondIndex i j))
        ((A.read_local v.val q).weak (secondIndex i j)))
      (ae_restrict_of_ae (A.read_add u.val v.val q))
  rw [← vol_top]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

theorem second_smul (t : ℝ) (u : A.Space 2 δ) (q : A.Index) :
    A.second (t • u) q =ᵐ[volume] t • A.second u q := by
  have hh (i j : Fin 3) :=
    HasWeakDeriv.eq_of_source ((A.read_local (t • u).val q).weak (secondIndex i j))
      (HasWeakDeriv.smul ((A.read_local u.val q).weak (secondIndex i j)) t)
      (ae_restrict_of_ae (A.read_smul t u.val q))
  rw [← vol_top]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hh i)] with x hx
  exact PiLp.ext fun i => PiLp.ext (hx i)

theorem second_zero (q : A.Index) : A.second (0 : A.Space 2 δ) q =ᵐ[volume] 0 := by
  simpa only [zero_smul] using A.second_smul 0 (0 : A.Space 2 δ) q

def xGraph (δ : ℝ) : Submodule ℝ (A.XTuple δ) where
  carrier := {z | ∀ q, ⇑(z.snd q) =ᵐ[volume] A.second z.fst q}
  zero_mem' := fun q => (Lp.coeFn_zero _ _ _).trans (A.second_zero q).symm
  add_mem' := fun {z v} hz hv q =>
    (Lp.coeFn_add (z.snd q) (v.snd q)).trans
      (((hz q).add (hv q)).trans (A.second_add z.fst v.fst q).symm)
  smul_mem' := by
    intro t z hz q
    refine (Lp.coeFn_smul t (z.snd q)).trans
      (EventuallyEq.trans ?_ (A.second_smul t z.fst q).symm)
    filter_upwards [hz q] with x hx using congrArg (t • ·) hx

theorem xGraph_closed (δ : ℝ) : IsClosed (A.xGraph δ : Set (A.XTuple δ)) := by
  refine IsSeqClosed.isClosed fun u v hu hv => ?_
  have h₁ : Continuous (fun z : A.XTuple δ => z.fst.val) := by fun_prop
  obtain ⟨k,hk,hp⟩ := A.partial_subseq ((h₁.tendsto v).comp hv)
  intro q
  have h₂ : Continuous (fun z : A.XTuple δ => z.snd q) := by fun_prop
  have ht := ((h₂.tendsto v).comp hv).comp hk.tendsto_atTop
  obtain ⟨l,hl,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh (n) : ⇑((u (k (l n))).snd q) =ᵐ[volume] A.second (u (k (l n))).fst q :=
    hu (k (l n)) q
  filter_upwards [he,ae_all_iff.mpr hh,ae_all_iff.mpr (hp q)] with x hx hn hd
  refine PiLp.ext fun i => PiLp.ext fun j => ?_
  have hc : Continuous (fun z : Hessian => z i j) := by fun_prop
  have hleft := (hc.tendsto _).comp hx
  have hright := (hd (secondIndex i j)).comp hl.tendsto_atTop
  exact tendsto_nhds_unique (hleft.congr fun n =>
    congrArg (fun z : Hessian => z i j) (hn n)) hright

abbrev XSpace (δ : ℝ) := ↥(A.xGraph δ)

instance xSpaceComplete : CompleteSpace (A.XSpace δ) :=
  (A.xGraph_closed δ).isComplete.completeSpace_coe

def reprX (u : A.XSpace δ) := A.repr u.val.fst

theorem x_eq (u : A.XSpace δ) (q : A.Index) :
    ⇑(u.val.snd q) =ᵐ[volume] hessian ⊤ (A.scalarPiece (A.reprX u) q) :=
  (u.property q).trans (A.second_ae _ _)

private theorem tuple_size {B J : Type*} [NormedAddCommGroup B] [Fintype J]
    (z : WithLp 1 (B × PiLp 1 (fun _ : J => Lp Hessian 4 (volume : Measure X)))) :
    ‖z‖ₑ = ‖z.fst‖ₑ + ∑ q, ‖z.snd q‖ₑ := by
  rw [← ofReal_norm,WithLp.prod_norm_eq_of_L1,PiLp.norm_eq_of_L1,
    ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),ofReal_norm]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => ofReal_norm _)

theorem x_size (u : A.XSpace δ) :
    ‖u‖ₑ = ‖u.val.fst‖ₑ + ∑ q, ‖u.val.snd q‖ₑ := tuple_size u.val

theorem xNorm_eq (u : A.XSpace δ) : ‖u‖ₑ = A.xNorm δ (A.reprX u) := by
  rw [A.x_size,A.norm_eq]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun q _ =>
    (Lp.enorm_def _).trans (eLpNorm_congr_ae (A.x_eq u q)))

end CoreAtlas
end Curvature.Weighted.Elliptic
