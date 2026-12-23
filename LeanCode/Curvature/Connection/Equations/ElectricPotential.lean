import Curvature.Connection.Equations.Current
import Curvature.Connection.Equations.ElectricEntry
import Curvature.Connection.Equations.ElectricModel
import Curvature.Connection.Equations.ElectricSkew
import Curvature.Connection.Equations.LapseValues

/-!
# The skew potential of the electric curvature in a setting

Lemma `st:massless-baseline:electric-skew`. The formulas of the frame algebra are evaluated at the
points of a smooth maximal vacuum setting. The coefficients of the quadratic term and of the
divergence are taken once in the product of all vacuum frames, so they are fixed before the setting.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

universe u v w

open Family

/-! ### Fixed coefficients -/

namespace Hom

variable {B B' : Type*} [CommRing B] [Algebra ℝ B] [CommRing B'] [Algebra ℝ B']
    {E : FrameAlgebra B} {E' : FrameAlgebra B'} (φ : Hom E E')

theorem r (i l j : Fin 3) : φ.map (E.r i l j) = E'.r i l j := φ.A _ _ _
theorem k (i j : Fin 3) : φ.map (E.k i j) = E'.k i j := by
  rw [FrameAlgebra.k,FrameAlgebra.k,map_neg,φ.A]
theorem el (i j : Fin 3) : φ.map (E.el i j) = E'.el i j :=
  congrArg (fun U : Matrix (Fin 4) (Fin 4) B' => U i.succ 0) (φ.mat_F j.succ 0)

theorem spaceRest (s u : Fin 3) (α γ : Fin 4) :
    φ.map (Recovery.spaceRest E s u α γ) = Recovery.spaceRest E' s u α γ := by
  refine congrArg (fun U : Matrix (Fin 4) (Fin 4) B' => U α γ) (?_ :
    φ.mat (Recovery.spaceRest E s u) = Recovery.spaceRest E' s u)
  rw [Recovery.spaceRest,Recovery.spaceRest,mat_add,mat_lie,mat_A,mat_A,← neg_one_smul ℝ,
    mat_real,mat_sum,← neg_one_smul ℝ (∑ p : Fin 3, _ : Matrix (Fin 4) (Fin 4) B')]
  simp only [mat_smul,mat_A,Recovery.bracketCoeff,map_sub,φ.r]

theorem electricQ (a b : Fin 3) : φ.map (E.electricQ a b) = E'.electricQ a b := by
  rw [FrameAlgebra.electricQ,map_sum]
  exact Finset.sum_congr rfl fun p _ => φ.spaceRest p b _ _

theorem electricD (a b : Fin 3) : φ.map (E.electricD a b) = E'.electricD a b := by
  rw [FrameAlgebra.electricD,FrameAlgebra.electricD,map_sub,φ.electricQ]
  split_ifs
  · rw [map_smul,map_sum]
    simp only [φ.electricQ]
  · rw [map_zero]

end Hom

/-- The coefficients of `D` and of the divergence of `E`, chosen before the frame. -/
theorem electric_lists : ∃ (c : Fin 3 → Fin 3 → (space * space).Index → ℝ)
    (c' : Fin 3 → (space * space.d).Index → ℝ), ∀ m : VacuumFrame.{u},
      (∀ a b, m.frame.electricD a b = ∑ h, c a b h • m.frame.value (space * space) h) ∧
      ∀ b, ∑ a, m.frame.d a (m.frame.el a b) = ∑ h, c' b h • m.frame.value (space * space.d) h := by
  choose c hc using fun a b => FrameAlgebra.exists_values (fun m : VacuumFrame.{u} => m.frame)
    (allVacuum.{u}.electricD_mem a b)
  choose c' hc' using fun b => FrameAlgebra.exists_values (fun m : VacuumFrame.{u} => m.frame)
    (FrameAlgebra.div_el_mem allVacuum_vacuum.{u} b)
  refine ⟨c,c',fun m => ⟨fun a b => (m.proj.electricD a b).symm.trans (hc a b m),
    fun b => Eq.trans ?_ (hc' b m)⟩⟩
  have h : m.proj.map (∑ a, allVacuum.d a (allVacuum.el a b)) =
      ∑ a, m.frame.d a (m.frame.el a b) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => (m.proj.d a _).trans (congrArg _ (m.proj.el a b))
  exact h.symm

/-! ### The setting -/

namespace Setting

variable {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The frame of a vacuum setting. -/
def vacuumFrame (hv : C.metric.Vacuum) : VacuumFrame where
  carrier := smoothAlgebra I M
  frame := C.algebra
  vacuum := C.algebra_vacuum hv

/-- `U_{apb} = (A_b)^p_a + δ_pb β_a - δ_ab β_p`. -/
def electricU (a p b : Fin 3) (z : M) : ℝ :=
  C.A b.succ z p.succ a.succ + (if p = b then C.beta a z else 0) - if a = b then C.beta p z else 0

/-- `Q_ab = ∑_p ([A_p,A_b] - ∑_l C_pb^l A_l)^p_a`. The commutator is the one of the full four
dimensional matrices. -/
def electricQ (a b : Fin 3) (z : M) : ℝ :=
  ∑ p : Fin 3, (comm (C.A p.succ z) (C.A b.succ z) -
    ∑ l : Fin 3, C.structureCoeff p.succ b.succ l.succ z • C.A l.succ z) p.succ a.succ

/-- `D_ab = Q_ab - ½ δ_ab ∑_i Q_ii`. -/
def electricD (a b : Fin 3) (z : M) : ℝ :=
  C.electricQ a b z - 1/2 * (if a = b then 1 else 0) * ∑ i, C.electricQ i i z

theorem ev_skewU (a p b : Fin 3) (z : M) :
    ev I z (C.algebra.skewU a p b) = C.electricU a p b z := by
  simp only [FrameAlgebra.skewU,map_sub,map_add,apply_ite (ev I z),map_zero,C.ev_β]
  rfl

theorem ev_bracket (s u p : Fin 3) (z : M) :
    ev I z (Recovery.bracketCoeff C.algebra s u p) = C.structureCoeff s.succ u.succ p.succ z :=
  (Recovery.ev_bracketCoeff C s u p z).trans ((C.spatial_structure s u z).2 p).symm

theorem ev_electricQ (a b : Fin 3) (z : M) :
    ev I z (C.algebra.electricQ a b) = C.electricQ a b z := by
  rw [FrameAlgebra.electricQ,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine congrArg (fun U : Mat => U p.succ a.succ) ((Recovery.evm_spaceRest C p b z).trans ?_)
  rw [Recovery.spaceRemainder,neg_add_eq_sub]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun l _ => ?_)
  rw [(C.spatial_structure p b z).2 l]
  rfl

theorem ev_electricD (a b : Fin 3) (z : M) :
    ev I z (C.algebra.electricD a b) = C.electricD a b z := by
  rw [FrameAlgebra.electricD,electricD,map_sub,C.ev_electricQ]
  split_ifs
  · simp only [map_smul,map_sum,C.ev_electricQ,smul_eq_mul,mul_one]
  · simp

theorem algebra_el (i j : Fin 3) : (C.algebra.el i j).1 = C.electric i j :=
  funext fun z => C.ev_el i j z

theorem algebra_skewU (a p b : Fin 3) : (C.algebra.skewU a p b).1 = C.electricU a p b :=
  funext fun z => C.ev_skewU a p b z

theorem algebra_electricD (a b : Fin 3) : (C.algebra.electricD a b).1 = C.electricD a b :=
  funext fun z => C.ev_electricD a b z

theorem electricU_skew (a p b : Fin 3) (z : M) : C.electricU a p b z = -C.electricU p a b z := by
  have h := congrArg (ev I z) (C.algebra.skewU_skew a p b)
  rwa [map_neg,C.ev_skewU,C.ev_skewU] at h

theorem ev_values {S : Family} (c : S.Index → ℝ) (z : M) :
    ev I z (∑ h, c h • C.algebra.value S h) = ∑ h, c h * C.value S h z := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun h _ => map_smul (ev I z) _ _

variable (hv : C.metric.Vacuum)
include hv

/-- `E_ab = ∑_p d_p U_apb + D_ab` with `E_ab = 𝓡(e_a,T,e_b,T)`. -/
theorem electric_potential (a b : Fin 3) (z : M) :
    C.electric a b z = ∑ p, C.d (C.electricU a p b) z p + C.electricD a b z := by
  have h := congrArg (ev I z) (FrameAlgebra.el_skew (C.algebra_vacuum hv) a b)
  rw [C.ev_el,map_add,map_sum,C.ev_electricD] at h
  refine h.trans (congrArg (· + _) (Finset.sum_congr rfl fun p _ => ?_))
  rw [C.ev_d,C.algebra_skewU]

/-- `∑_a d_a E_ab = ½ ∑ C_ap^l d_l U_apb + ∑_a d_a D_ab`. -/
theorem electric_divergence (b : Fin 3) (z : M) : ∑ a, C.d (C.electric a b) z a =
    1/2 * ∑ a : Fin 3, ∑ p : Fin 3, ∑ l : Fin 3,
      C.structureCoeff a.succ p.succ l.succ z * C.d (C.electricU a p b) z l +
        ∑ a, C.d (C.electricD a b) z a := by
  have h := congrArg (ev I z) (FrameAlgebra.div_el (C.algebra_vacuum hv) b)
  simpa only [map_add,map_sum,map_smul,map_mul,C.ev_d,C.ev_bracket,C.algebra_el,C.algebra_skewU,
    C.algebra_electricD,smul_eq_mul] using h

end Setting

/-- **Lemma** `st:massless-baseline:electric-skew`. The coefficients `c` of the quadratic form `D`
in the entries of the spatial connection and the coefficients `c'` of the combination of products
`A dA` are chosen before the setting. -/
theorem electric_skew_potential : ∃ (c : Fin 3 → Fin 3 → (space * space).Index → ℝ)
    (c' : Fin 3 → (space * space.d).Index → ℝ),
    ∀ {E : Type v} {H : Type w} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t), C.metric.Vacuum →
      (∀ a b z, C.electric a b z =
        C.metric.four z (C.e a.succ z) (C.e 0 z) (C.e b.succ z) (C.e 0 z)) ∧
      (∀ a p b z, C.electricU a p b z = -C.electricU p a b z) ∧
      (∀ a b z, C.electricD a b z = ∑ h, c a b h * C.value (space * space) h z) ∧
      (∀ a b z, C.electric a b z = ∑ p, C.d (C.electricU a p b) z p + C.electricD a b z) ∧
      (∀ b z, ∑ a, C.d (C.electric a b) z a = 1/2 * ∑ a : Fin 3, ∑ p : Fin 3, ∑ l : Fin 3,
        C.structureCoeff a.succ p.succ l.succ z * C.d (C.electricU a p b) z l +
          ∑ a, C.d (C.electricD a b) z a) ∧
      ∀ b z, ∑ a, C.d (C.electric a b) z a = ∑ h, c' b h * C.value (space * space.d) h z := by
  obtain ⟨c,c',hc⟩ := electric_lists.{u}
  refine ⟨c,c',fun C hv => ⟨fun a b z => C.electric_four a b z,C.electricU_skew,fun a b z => ?_,
    C.electric_potential hv,C.electric_divergence hv,fun b z => ?_⟩⟩
  · have h : C.algebra.electricD a b = ∑ h, c a b h • C.algebra.value (space * space) h :=
      (hc (C.vacuumFrame hv)).1 a b
    exact (C.ev_electricD a b z).symm.trans ((congrArg (ev _ z) h).trans (C.ev_values _ z))
  · have h : ∑ a, C.algebra.d a (C.algebra.el a b) =
        ∑ h, c' b h • C.algebra.value (space * space.d) h := (hc (C.vacuumFrame hv)).2 b
    refine Eq.trans ?_ ((congrArg (ev _ z) h).trans (C.ev_values _ z))
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ =>
      (congrArg (fun f => C.d f z a) (C.algebra_el a b)).symm.trans (C.ev_d z a _).symm

end Curvature.Connection
