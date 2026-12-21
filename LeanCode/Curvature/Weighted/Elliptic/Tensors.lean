import Curvature.Weighted.Elliptic.Arrays
import Curvature.Weighted.Elliptic.Frames
import Curvature.Weighted.Products.Localize

/-!
# Real tensor classes in the fixed atlas

For `st:weighted-elliptic-b:AE-class`, take the subspace of
Euclidean tuples arising from tensor fields. Its norm is exactly
the partition norm. The tuple forgets precisely the sets of zero
geometric volume, including in rank zero.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
variable {a b s : ℕ} {δ : ℝ} {T S : Tensor.Field X M a b}

section Linearity

omit [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
def componentsLinear (c : OpenPartialHomeomorph M X) (a b : ℕ) :
    Tensor.Field X M a b →ₗ[ℝ] (X → Components a b) where
  toFun := components c
  map_add' T S := by
    funext x
    refine PiLp.ext fun i => ?_
    change Tensor.inChart Initial.basis c (T+S) i.1 i.2 x =
      Tensor.inChart Initial.basis c T i.1 i.2 x + Tensor.inChart Initial.basis c S i.1 i.2 x
    simp only [Tensor.inChart,Pi.add_apply,map_add]
  map_smul' t T := by
    funext x
    refine PiLp.ext fun i => ?_
    change Tensor.inChart Initial.basis c (t • T) i.1 i.2 x =
      t • Tensor.inChart Initial.basis c T i.1 i.2 x
    simp only [Tensor.inChart,Pi.smul_apply,map_smul]

omit [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem LocalTensor.zero (a b s : ℕ) : LocalTensor s (0 : Tensor.Field X M a b) := by
  intro c _
  change LocalSobolev _ _ (componentsLinear c a b 0)
  rw [map_zero]
  exact classical_localSobolev contDiffOn_const

omit [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem LocalTensor.add (ht : LocalTensor s T) (hs : LocalTensor s S) : LocalTensor s (T+S) := by
  intro c hc
  change LocalSobolev _ _ (componentsLinear c a b (T+S))
  rw [map_add]
  refine ⟨fun K hK hk =>
    ((ht c hc).localL2 K hK hk).add ((hs c hc).localL2 K hK hk),fun α => ?_⟩
  obtain ⟨u,hu,hd⟩ := (ht c hc).exists_deriv α
  obtain ⟨v,hv,he⟩ := (hs c hc).exists_deriv α
  exact ⟨u+v,fun K hK hk => (hu K hK hk).add (hv K hK hk),Sobolev.HasWeakDeriv.add hd he⟩

omit [ConnectedSpace M] [T2Space M] [SecondCountableTopology M] [IsManifold I ∞ M] in
theorem LocalTensor.smul (ht : LocalTensor s T) (t : ℝ) : LocalTensor s (t • T) := by
  intro c hc
  change LocalSobolev _ _ (componentsLinear c a b (t • T))
  rw [map_smul]
  exact (ht c hc).const_smul t

end Linearity

namespace CoreAtlas
variable (A : CoreAtlas M)

def tensorPieceLinear (a b : ℕ) (q : A.Index) :
    Tensor.Field X M a b →ₗ[ℝ] (X → Components a b) where
  toFun := fun T => A.piece q (componentsLinear (A.chart q) a b T)
  map_add' T S := by
    funext x
    by_cases h : x ∈ (A.chart q).target <;> simp [piece,h,smul_add]
  map_smul' t T := by
    funext x
    by_cases h : x ∈ (A.chart q).target
    · simp only [piece,indicator_of_mem h,map_smul,Pi.smul_apply,RingHom.id_apply]
      exact smul_comm _ _ _
    · simp [piece,h]

def tensorClasses (a b s : ℕ) (δ : ℝ) : Submodule ℝ (A.FrameSpace (Components a b) s δ) where
  carrier := {z | ∃ T : Tensor.Field X M a b, LocalTensor s T ∧
    ∀ q, A.read z q =ᵐ[volume] A.tensorPieceLinear a b q T}
  zero_mem' := by
    refine ⟨0,LocalTensor.zero a b s,fun q => ?_⟩
    rw [map_zero]
    exact A.read_zero q
  add_mem' := by
    rintro z w ⟨T,ht,hz⟩ ⟨S,hs,hw⟩
    refine ⟨T+S,ht.add hs,fun q => ?_⟩
    rw [map_add]
    exact (A.read_add z w q).trans ((hz q).add (hw q))
  smul_mem' := by
    rintro t z ⟨T,ht,hz⟩
    refine ⟨t • T,ht.smul t,fun q => ?_⟩
    rw [map_smul]
    apply (A.read_smul t z q).trans
    filter_upwards [hz q] with x hx using congrArg (t • ·) hx

abbrev TensorSpace (a b s : ℕ) (δ : ℝ) := ↥(A.tensorClasses a b s δ)

def tensorRepr (z : A.TensorSpace a b s δ) : Tensor.Field X M a b := z.property.choose

theorem tensor_compatible (z : A.TensorSpace a b s δ) (q : A.Index) :
    A.read z.val q =ᵐ[volume] A.tensorPiece (A.tensorRepr z) q := z.property.choose_spec.2 q

theorem tensor_size (z : A.TensorSpace a b s δ) :
    ‖z‖ₑ = A.tensorNorm s δ (A.tensorRepr z) :=
  A.read_norm_of_ae z.val (A.tensor_compatible z)

theorem tensor_mem (z : A.TensorSpace a b s δ) : A.MemTensor s δ (A.tensorRepr z) :=
  ⟨z.property.choose_spec.1,(A.tensor_size z).symm.trans_lt enorm_lt_top⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem tensor_ext {z w : A.TensorSpace a b s δ}
    (h : ∀ᵐ p ∂Harmonic.volumeMeasure hg, A.tensorRepr z p = A.tensorRepr w p) : z = w :=
  Subtype.ext (A.read_ext fun q => (A.tensor_compatible z q).trans
    ((A.tensorPiece_congr q h).trans (A.tensor_compatible w q).symm))

theorem tensor_eq_of_pieces (hg : IsRiemannian I g)
    (he : ∀ q, A.tensorPiece T q =ᵐ[volume] A.tensorPiece S q) :
    ∀ᵐ p ∂Harmonic.volumeMeasure hg, T p = S p := by
  have hp (q : A.Index) : ∀ᵐ p ∂Harmonic.volumeMeasure hg,
      p ∈ (A.chart q).source → A.tensorPiece T q (A.chart q p) = A.tensorPiece S q (A.chart q p) := by
    rw [← ae_restrict_iff' (A.chart q).open_source.measurableSet,chart_ae hg (A.atlas q)]
    filter_upwards [ae_restrict_of_ae (he q),ae_restrict_mem (A.chart q).open_target.measurableSet]
      with x hx hm
    rw [(A.chart q).right_inv hm]
    exact hx
  filter_upwards [ae_all_iff.mpr hp] with p h
  obtain ⟨q,hq⟩ := A.positive_cutoff p
  have hs := A.support_source q (subset_tsupport _ hq.ne')
  have ha := h q hs
  rw [tensorPiece,tensorPiece,A.piece_on _ _ ((A.chart q).map_source hs),
    A.piece_on _ _ ((A.chart q).map_source hs),(A.chart q).left_inv hs] at ha
  have hb := smul_right_injective _ hq.ne' ha
  apply (Tensor.components (Atlas.coordinateBasis (A.atlas q) hs Initial.basis) a b).injective
  funext ij
  obtain ⟨i,j⟩ := ij
  rw [← Tensor.inChart_apply Initial.basis (A.atlas q) hs,
    ← Tensor.inChart_apply Initial.basis (A.atlas q) hs]
  exact congrArg (fun z : Components a b => z (i,j)) hb

theorem exists_tensor_repr (hg : IsRiemannian I g) :
    A.MemTensor s δ T ↔ ∃ z : A.TensorSpace a b s δ,
      ∀ᵐ p ∂Harmonic.volumeMeasure hg, A.tensorRepr z p = T p := by
  constructor
  · rintro ⟨ht,hn⟩
    obtain ⟨u,hu⟩ := A.exists_frame (A.tensorPiece_local ht) hn
    let z : A.TensorSpace a b s δ := ⟨u,T,ht,hu⟩
    exact ⟨z,A.tensor_eq_of_pieces hg fun q => (A.tensor_compatible z q).symm.trans (hu q)⟩
  rintro ⟨z,hz⟩
  have hn : ‖z‖ₑ = A.tensorNorm s δ T :=
    A.read_norm_of_ae z.val fun q => (A.tensor_compatible z q).trans (A.tensorPiece_congr q hz)
  exact ⟨(A.tensor_mem z).1.congr hz,hn.symm.trans_lt enorm_lt_top⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
