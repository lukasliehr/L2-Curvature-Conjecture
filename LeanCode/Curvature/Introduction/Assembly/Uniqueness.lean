import Curvature.Introduction.Assembly.Comparison
import Curvature.Registration.CommonStrip

/-!
# Uniqueness against comparison records

The common strip theorem in the form used by the uniqueness item of
Theorem 1.19 (`thm:main`). Apply `st:zp-s030:strip` to the two
developments with the same datum and invert its isometry. The first-order
finiteness is needed on one side only, at every nonterminal common time.
-/

open Filter Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature
open Harmonic (X)
open Temporal (Leaf)
open TimeCut (leafCharts leafManifold)

local notation "S" => 𝓘(ℝ,X)

namespace Development

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    [T2Space M] [SecondCountableTopology M]
    {D : MaximalData} {J : Time.Forward} {g : BilinearField I M}
    {t : M → ℝ} {ι : D.M → M} {F : ℝ × D.M → M}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t s)]

section Symm
variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [FiniteDimensional ℝ E'] {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    [T2Space M'] [SecondCountableTopology M']
    {g' : BilinearField I' M'} {t' : M' → ℝ} {ι' : D.M → M'} {F' : ℝ × D.M → M'}
    [∀ s : J, ChartedSpace X (Leaf J.toDomain t' s)]
    [∀ s : J, IsManifold S ∞ (Leaf J.toDomain t' s)]
    {d : Development D I J g t ι F} {d' : Development D I' J g' t' ι' F'}

/-- The inverse of a labelled isomorphism. -/
def Isomorphism.symm (ψ : Isomorphism d d') : Isomorphism d' d where
  map := ψ.map.symm
  forward := ψ.inverse
  inverse := ψ.forward
  metric q u v := by
    have hc : (mfderiv I I' ψ.map (ψ.map.symm q)).comp (mfderiv I' I ψ.map.symm q) =
        mfderiv I' I' (ψ.map ∘ ψ.map.symm) q :=
      (mfderiv_comp q (ψ.map.contMDiff.mdifferentiable (by simp) _)
        (ψ.map.symm.contMDiff.mdifferentiable (by simp) q)).symm
    have hi : (ψ.map ∘ ψ.map.symm : M' → M') = id := funext ψ.map.apply_symm_apply
    have he (w : TangentSpace I' q) : (mfderiv I I' ψ.map (ψ.map.symm q)
        (mfderiv I' I ψ.map.symm q w) : E') = w := by
      refine (DFunLike.congr_fun hc w).trans ?_
      rw [hi,mfderiv_id]
      rfl
    have hg (p : M') (hp : p = q) (a b : E') : g' p a b = g' q a b := by rw [hp]
    refine (ψ.metric (ψ.map.symm q) _ _).symm.trans ?_
    refine (hg _ (ψ.map.apply_symm_apply q) _ _).trans ?_
    exact congrArg₂ (fun a b : E' => g' q a b) (he u) (he v)
  clock := by
    funext q
    exact (congrFun ψ.clock (ψ.map.symm q)).symm.trans
      (congrArg t' (ψ.map.apply_symm_apply q))
  labelled := by
    funext x
    exact (congrArg ψ.map.symm (congrFun ψ.labelled x).symm).trans (ψ.map.symm_apply_apply _)

end Symm

/-- Uniqueness of a smooth admissible development among all comparisons
of the same datum. Both product choices are determined by the remaining
fields, so the isomorphism is one of the underlying records. -/
theorem comparison_isomorphism [MeasurableSpace M] [BorelSpace M] (d : Development D I J g t ι F)
    (hd : d.Smooth) (ha : d.Admissible) (C : Comparison D)
    (h : d.CommonFiniteness C.development) :
    Nonempty ((d.labelled hd).ClockIsomorphism C.fields) := by
  let K := J.common C.J
  let hK := J.common_left C.J
  let hK' := J.common_right C.J
  let A := TimeCut.restrict d.space (K := K.toDomain) hK
  let B := TimeCut.restrict C.development.space (K := K.toDomain) hK'
  letI := A.charts
  letI := A.manifold
  letI := B.charts
  letI := B.manifold
  letI := leafCharts (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafManifold (t := t) (K := K.toDomain) (J := J.toDomain) hK
  letI := leafCharts (t := C.t) (K := K.toDomain) (J := C.J.toDomain) hK'
  letI := leafManifold (t := C.t) (K := K.toDomain) (J := C.J.toDomain) hK'
  obtain ⟨ψ,_⟩ := d.common_strip C.development hd ha C.smooth C.admissible h
  let φ := ψ.symm
  exact ⟨⟨φ.map,φ.forward,φ.inverse,φ.metric,φ.clock,φ.labelled⟩⟩

end Development
end Curvature
