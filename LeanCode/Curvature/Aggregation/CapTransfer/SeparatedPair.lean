import Curvature.Aggregation.CapInputs.GeometryClaims
import Curvature.Aggregation.CapInputs.ScalarData
import Curvature.Aggregation.CapTransfer.Contraction

/-!
# Separation of the two angles for a cap pair

For Lemma `st:fd144-1:separate`. The normals of a cap pair on the closed slab, in the components of
any Borel orthonormal frame, satisfy the hypotheses of the weighted separation lemma with the
constants of the datum. The increments of that lemma are the vectors `w_σ` of the two caps. The
components of a normal monomial are Borel in the point and in the two angles.
-/

open Filter Set MeasureTheory Metric
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CapTransfer

open Angular (Space Sphere)
open Angular.Assembled (NormalMonomial PairScalar PairVector SeparatedCaps coefficientSize contract
  contract_le degreeWeight increments)
open CapInputs
open Optical Optical.AngularGeometry
open Optical.NormalData (Event)
open TransportCap (SliceFrame)

/-- The points of the closed slab. -/
abbrev SlabPoint (S : ℝ) : Type := {q : Event // q.1 ∈ Icc (0:ℝ) S}

/-! ### Borel monomials -/

section Monomial

variable {o : ℕ} (T : NormalMonomial o)

theorem vector_measurable (f : PairVector) (i : Fin 3) :
    Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      f.eval (∑ j, p.1 j * p.2 j) p.1 p.2 i := by
  cases f <;> simp only [PairVector.eval,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    fun_prop

theorem scalar_measurable (f : PairScalar) :
    Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f.eval (∑ j, p.1 j * p.2 j) := by
  cases f <;> simp only [PairScalar.eval] <;> fun_prop

/-- The components of a monomial are Borel functions of the components of the two normals. -/
theorem monomial_measurable (J : Fin o → Fin 3) :
    Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      T.value (fun u v => ∑ i, u i * v i) (fun u => u) p.1 p.2 J := by
  have h₁ (l : List PairScalar) : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (l.map (PairScalar.eval (∑ j, p.1 j * p.2 j))).prod := by
    induction l with
    | nil => exact measurable_const
    | cons f l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (scalar_measurable f).mul ih
  have h₂ (l : List (PairVector × PairVector)) :
      Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (l.map fun f =>
        ∑ i, f.1.eval (∑ j, p.1 j * p.2 j) p.1 p.2 i *
          f.2.eval (∑ j, p.1 j * p.2 j) p.1 p.2 i).prod := by
    induction l with
    | nil => exact measurable_const
    | cons f l ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (Finset.measurable_fun_sum _ fun i _ =>
        (vector_measurable f.1 i).mul (vector_measurable f.2 i)).mul ih
  have h₃ : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∏ i, (T.slots i).eval (∑ j, p.1 j * p.2 j) p.1 p.2 (J i) :=
    Finset.measurable_fun_prod _ fun i _ => vector_measurable (T.slots i) (J i)
  have h₄ : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (∑ j, p.1 j * p.2 j - 1) ^ T.a * (1 - (∑ j, p.1 j * p.2 j) ^ 2) ^ T.b := by fun_prop
  exact (((h₁ T.scalars).mul (h₂ T.pairs)).mul h₃).div h₄

end Monomial

/-! ### The normals of a cap pair -/

variable {S Kg : ℝ} {G : ChartedSlab S Kg} (e : SliceFrame G.slab)

/-- The components of the monomial `T` in the normals `N_ω`, `N_ω'` at a point of the slab. -/
def monomial {o : ℕ} (T : NormalMonomial o) (q : Event) (θ θ' : Sphere) (J : Fin o → Fin 3) : ℝ :=
  T.value (fun u v => G.slab.slice q u v) (fun u => (e.basis q).equivFun u) (G.N q θ) (G.N q θ') J

/-- The scalar product in the components of the frame. -/
theorem frame_product {q : Event} (hq : q.1 ∈ Icc 0 S) (u v : Space) :
    G.slab.slice q u v = ∑ i, (e.basis q).equivFun u i * (e.basis q).equivFun v i :=
  (e.ortho q hq).bilinear u v

/-- The components of the normals are jointly Borel on the slab times the sphere. -/
theorem normal_measurable (i : Fin 3) :
    Measurable fun p : SlabPoint S × Sphere => (e.basis p.1.1).equivFun (G.N p.1.1 p.2) i := by
  have h := e.vector_borel (B := (univ : Set Sphere)) (TransportCap.borel_normal G.phase)
  have h₁ : Measurable fun p : SlabPoint S × Sphere => e.vector p.1.1 (G.N p.1.1 p.2) := by
    refine h.comp (Measurable.subtype_mk (f := fun p : SlabPoint S × Sphere => (p.1.1,p.2)) ?_
      (h := fun p => ⟨⟨p.1.2,mem_univ _⟩,mem_univ _⟩))
    fun_prop
  have h₂ : Measurable fun p : SlabPoint S × Sphere => e.vector p.1.1 (G.N p.1.1 p.2) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp h₁
  have h₃ : (fun p : SlabPoint S × Sphere => (e.basis p.1.1).equivFun (G.N p.1.1 p.2) i) =
      fun p => e.vector p.1.1 (G.N p.1.1 p.2) i :=
    funext fun p => (e.vector_coord p.1.2 _ _).symm
  exact h₃ ▸ h₂

/-- The monomial in the components of the two normals. -/
theorem monomial_components {o : ℕ} (T : NormalMonomial o) {q : Event} (hq : q.1 ∈ Icc 0 S)
    (θ θ' : Sphere) (J : Fin o → Fin 3) : monomial e T q θ θ' J =
      T.value (fun u v => ∑ i, u i * v i) (fun u => u) ((e.basis q).equivFun (G.N q θ))
        ((e.basis q).equivFun (G.N q θ')) J := by
  have h := T.value_frame (g := fun u v => G.slab.slice q u v) (e.basis q).equivFun.toLinearMap
    (frame_product e hq) (G.N q θ) (G.N q θ') J
  simp only [LinearEquiv.coe_coe] at h
  exact h

/-- The components of the monomial are jointly Borel on the slab times both spheres. -/
theorem slab_monomial {o : ℕ} (T : NormalMonomial o) (J : Fin o → Fin 3) :
    Measurable fun p : SlabPoint S × (Sphere × Sphere) =>
      monomial e T p.1.1 p.2.1 p.2.2 J := by
  have h₁ : Measurable fun p : SlabPoint S × (Sphere × Sphere) =>
      (e.basis p.1.1).equivFun (G.N p.1.1 p.2.1) := measurable_pi_iff.mpr fun i =>
    (normal_measurable e i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h₂ : Measurable fun p : SlabPoint S × (Sphere × Sphere) =>
      (e.basis p.1.1).equivFun (G.N p.1.1 p.2.2) := measurable_pi_iff.mpr fun i =>
    (normal_measurable e i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h₃ := (monomial_measurable T J).comp (h₁.prodMk h₂)
  refine (congrArg Measurable (funext fun p => ?_)).mp h₃
  exact (monomial_components e T p.1.2 p.2.1 p.2.2 J).symm

variable {κ : GeometryConstants} (P : GeometryPair κ G)

/-- The normals of a cap pair satisfy the hypotheses of the separation lemma with the supports
`B_ν`, `B_ν'` and the constants of the datum. -/
theorem separated : SeparatedCaps (X := SlabPoint S) (T := fun _ => Space)
    (fun x u v => G.slab.slice x.1 u v) (fun x => e.basis x.1) (fun θ x => G.N x.1 θ)
    P.spectral.Λ κ.A κ.K κ.r₀ P.spectral.c (P.ν 0) (P.ν 1) (P.B 0) (P.B 1) := by
  have hc (m : Fin 2) : P.ν m ∈ P.B m := (P.cap m).center_mem
  have hm {α : Sphere} (h : α ∈ P.B 0 ∪ P.B 1 ∪ {P.ν 0,P.ν 1}) : α ∈ P.B 0 ∪ P.B 1 := by
    rcases h with h | rfl | rfl
    · exact h
    · exact .inl (hc 0)
    · exact .inr (hc 1)
  have hv (θ : Sphere) (i : Fin 3) :
      Measurable fun x : SlabPoint S => (e.basis x.1).equivFun (G.N x.1 θ) i :=
    (normal_measurable e i).comp (measurable_id.prodMk measurable_const)
  exact {
    orthonormal := fun x => frame_product e x.2
    borel := hv _
    borel' := hv _
    unit := fun x α _ => Optical.PhaseSlab.normal_unit G.phase x.2 (mem_univ α)
    frequency := ScalarPair.one_le_Λ _
    weight := zero_lt_one.trans_le κ.one_le_A
    chord := κ.one_le_K
    separation := κ.one_le_r₀
    width := P.spectral.c_pos
    margin := P.margin
    distance := P.far
    cap := fun _ h => P.mem_B.mp h
    cap' := fun _ h => P.mem_B.mp h
    chords := fun x α hα β hβ => P.chord x.1 x.2 α (hm hα) β (hm hβ)
    sign := fun x α hα β hβ => by
      rcases hm hα with h₁ | h₁ <;> rcases hm hβ with h₂ | h₂
      · exact (P.within_cap x.2 h₁ h₂).2.2.le
      · exact P.sign x.1 x.2 α h₁ β h₂
      · exact (P.sign x.1 x.2 β h₂ α h₁).trans_eq (G.s_symm x.2 β α)
      · exact (P.within_cap x.2 h₁ h₂).2.2.le }

/-- The increments of the separation lemma are the vectors `w_σ` of the two caps. -/
theorem increments_eq (x : SlabPoint S) (θ θ' : Sphere) (i : Fin 3) :
    (increments (fun x : SlabPoint S => e.basis x.1) (fun θ x => G.N x.1 θ) P.spectral.Λ
      (P.ν 0) (P.ν 1) θ θ' x).1 i = e.vector x.1 ((P.cap 0).w x.1 θ) i ∧
    (increments (fun x : SlabPoint S => e.basis x.1) (fun θ x => G.N x.1 θ) P.spectral.Λ
      (P.ν 0) (P.ν 1) θ θ' x).2 i = e.vector x.1 ((P.cap 1).w x.1 θ') i :=
  ⟨(e.vector_coord x.2 _ i).symm,(e.vector_coord x.2 _ i).symm⟩

end Curvature.Aggregation.CapTransfer
