import Curvature.FIO.Coupled.Fourier
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert spaces for the two branches

Definition `st:fio-b:coupled-setting`. A point of the first-order
domain stores the pair and the uniquely determined pair obtained
by multiplication by the Euclidean frequency radius. This closed
graph has exactly the required square-sum norm.
-/

open Filter Set MeasureTheory
open scoped ENNReal InnerProductSpace Topology
noncomputable section

namespace Curvature.FIO
open Sobolev (Hs)

abbrev Pair (E : Type*) := PiLp 2 fun _ : Fin 2 => E
abbrev H := Pair Scalar
abbrev G := Pair Scalar
abbrev H₁ := Pair (Hs 1 3 ℂ)
abbrev Graph := WithLp 2 (H × H)

theorem pair_norm {E : Type*} [NormedAddCommGroup E] (u : Pair E) :
    ‖u‖^2 = ‖u 0‖^2 + ‖u 1‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]

def Radius (u v : H) := ∀ i, ∀ᵐ ξ ∂volume, v i ξ = ‖ξ‖ • u i ξ

theorem Radius.unique {u v w : H} (hv : Radius u v) (hw : Radius u w) : v = w :=
  PiLp.ext fun i => Lp.ext (by filter_upwards [hv i,hw i] with ξ h h' using h.trans h'.symm)

def X₁ : Submodule ℂ Graph where
  carrier := {z | Radius z.fst z.snd}
  zero_mem' := by
    intro i
    change ∀ᵐ ξ ∂volume, (0:Scalar) ξ = ‖ξ‖ • (0:Scalar) ξ
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure X)] with ξ h
    rw [h,Pi.zero_apply,smul_zero]
  add_mem' := by
    intro z w hz hw i
    change ∀ᵐ ξ ∂volume, (z.snd i + w.snd i) ξ = ‖ξ‖ • (z.fst i + w.fst i) ξ
    filter_upwards [hz i,hw i,Lp.coeFn_add (z.snd i) (w.snd i),
      Lp.coeFn_add (z.fst i) (w.fst i)] with ξ ha hb hc hd
    rw [hc,hd,Pi.add_apply,Pi.add_apply,ha,hb,smul_add]
  smul_mem' := by
    intro c z hz i
    change ∀ᵐ ξ ∂volume, (c • z.snd i) ξ = ‖ξ‖ • (c • z.fst i) ξ
    filter_upwards [hz i,Lp.coeFn_smul c (z.snd i),Lp.coeFn_smul c (z.fst i)] with ξ ha hb hc
    rw [hb,hc,Pi.smul_apply,Pi.smul_apply,ha,smul_comm]

def value : X₁ →L[ℂ] H := (WithLp.fstL 2 ℂ H H).comp X₁.subtypeL
def radius : X₁ →L[ℂ] H := (WithLp.sndL 2 ℂ H H).comp X₁.subtypeL

theorem radius_ae (z : X₁) : Radius (value z) (radius z) := z.property

theorem value_injective : Function.Injective value := by
  intro z w h
  have he : radius z = radius w := Radius.unique (h ▸ radius_ae z) (radius_ae w)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext h he))

theorem graph_norm (z : X₁) : ‖z‖^2 = ‖value z‖^2 + ‖radius z‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 z.val

theorem domain_iff (u : H) :
    u ∈ Set.range value ↔ ∀ i, MemLp (fun ξ : X => ‖ξ‖ • u i ξ) 2 := by
  constructor
  · rintro ⟨z,rfl⟩ i
    exact (Lp.memLp (radius z i)).ae_eq (radius_ae z i)
  · intro h
    let v : H := WithLp.toLp 2 fun i => (h i).toLp _
    have hv : Radius u v := fun i => (h i).coeFn_toLp
    exact ⟨⟨WithLp.toLp 2 (u,v),hv⟩,rfl⟩

theorem graph_closed : IsClosed (X₁ : Set Graph) := by
  apply IsSeqClosed.isClosed
  intro z w hz hw i
  let L := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin 2 => Scalar) i
  have h₁ : Tendsto (fun n => (z n).fst i) atTop (𝓝 (w.fst i)) :=
    ((L.comp (WithLp.fstL 2 ℂ H H)).continuous.tendsto w).comp hw
  have h₂ : Tendsto (fun n => (z n).snd i) atTop (𝓝 (w.snd i)) :=
    ((L.comp (WithLp.sndL 2 ℂ H H)).continuous.tendsto w).comp hw
  obtain ⟨j,hj,hv⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨k,hk,hr⟩ := (tendstoInMeasure_of_tendsto_Lp (h₂.comp hj.tendsto_atTop)).exists_seq_tendsto_ae
  have he (n : ℕ) : ∀ᵐ ξ ∂volume, (z n).snd i ξ = ‖ξ‖ • (z n).fst i ξ := hz n i
  filter_upwards [hv,hr,ae_all_iff.mpr he] with ξ h h' e
  exact tendsto_nhds_unique h' (((h.comp hk.tendsto_atTop).const_smul ‖ξ‖).congr'
    (.of_forall fun n => (e (j (k n))).symm))

instance : CompleteSpace X₁ := graph_closed.isComplete.completeSpace_coe

end Curvature.FIO
