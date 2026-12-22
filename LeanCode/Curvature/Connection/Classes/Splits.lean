import Curvature.Connection.Classes.TemporalSource
import Curvature.Connection.Classes.Setting
import Curvature.Connection.Equations.Commutator
import Curvature.Connection.Equations.Temporals

/-!
# Divergence splits on a setting

The class statements in Proposition `st:connection:q-equation` and Lemma
`st:connection:J-spatial`, and Lemmas `st:fd040-1:current`,
`st:fd040-1:momentum`, `st:fd040-1:first-order`, `st:fd040-1:curvature`,
`st:fd040-1:cubic`, `st:fd040-1:time-commutator`, `st:fd040-1:lapse`,
`st:fd040-1:lapse-second` and `st:fd040-1:space-commutator`. Each follows by
evaluating the identity and the membership of the frame algebra.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

open Family

local notation "Mat₄" => Matrix (Fin 4) (Fin 4)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-! ### Transfer of matrices and component functions -/

theorem matrix_real {S : Family} {U : Mat₄ (smoothAlgebra I M)} {V : M → Mat}
    (hU : ∀ p, evm I p U = V p) (h : ∀ u v, U u v ∈ C.algebra.cls ℝ S) (u v : Fin 4) :
    (fun p => V p u v) ∈ C.cls ℝ S := by
  have h := C.cls_real (h u v)
  rwa [show (U u v).1 = fun p => V p u v from
    funext fun p => congrArg (fun W : Mat => W u v) (hU p)] at h

theorem matrix_laurent {S : Family} {U : Mat₄ (smoothAlgebra I M)} {V : M → Mat}
    (hU : ∀ p, evm I p U = V p) (h : ∀ u v, U u v ∈ C.algebra.cls C.algebra.laurent S)
    (u v : Fin 4) : (fun p => V p u v) ∈ C.cls C.laurent S := by
  have h := C.cls_laurent (h u v)
  rwa [show (U u v).1 = fun p => V p u v from
    funext fun p => congrArg (fun W : Mat => W u v) (hU p)] at h

theorem scalar_laurent {S : Family} {x : smoothAlgebra I M} {f : M → ℝ}
    (hx : ∀ p, ev I p x = f p) (h : x ∈ C.algebra.cls C.algebra.laurent S) :
    f ∈ C.cls C.laurent S := by
  have h := C.cls_laurent h
  rwa [show x.1 = f from funext hx] at h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Matrices given by the frame algebra are smooth. -/
theorem smooth_matrix {U : Mat₄ (smoothAlgebra I M)} {V : M → Mat} (hU : ∀ p, evm I p U = V p)
    (u v : Fin 4) : SmoothScalar I fun p => V p u v := by
  rw [show (fun p => V p u v) = (U u v).1 from
    funext fun p => (congrArg (fun W : Mat => W u v) (hU p)).symm]
  exact (U u v).2

theorem smooth_K₀ (u v : Fin 4) : SmoothScalar I fun p => C.K₀ p u v :=
  smooth_matrix C.evm_K₀ u v

theorem smooth_Kmat (u v : Fin 4) : SmoothScalar I fun p => C.Kmat p u v :=
  smooth_matrix C.evm_K u v

/-- Members of a Laurent class are smooth. All sources and fluxes below are of this kind. -/
theorem smooth_cls {S : Family} {f : M → ℝ} (hf : f ∈ C.cls C.laurent S) : SmoothScalar I f :=
  C.smooth_laurent (C.isFamily S) hf

theorem val_a (i : Fin 3) : (C.algebra.a i).1 = C.a i := funext fun p => C.ev_a p i
theorem val_R (i l : Fin 3) : (C.algebra.R i l).1 = C.R i l := funext fun p => C.ev_R p i l
theorem val_β (l : Fin 3) : (C.algebra.β l).1 = C.beta l := funext fun p => C.ev_β p l
theorem val_r (i l j : Fin 3) : (C.algebra.r i l j).1 = fun p => C.r i p l j := rfl
theorem val_q (u v : Fin 3) : (C.algebra.A 0 u.succ v.succ).1 = fun p => C.q p u v := rfl
theorem val_T (f : smoothAlgebra I M) : (C.algebra.T f).1 = C.T f.1 := rfl
theorem val_d (i : Fin 3) (f : smoothAlgebra I M) :
    (C.algebra.d i f).1 = fun p => C.d f.1 p i := rfl

/-! ### Classes of the spatial current and of the undifferentiated matrix -/

theorem algebra_J (i : Fin 4) (p : M) : evm I p (C.algebra.J i) = C.Jform p (C.e i p) :=
  (C.evm_J i p).trans (C.Jform_frame i p).symm

theorem current_mem (hc : C.Coulomb) (hm : C.Momentum) (i : Fin 3) (u v : Fin 4) :
    (fun p => C.Jform p (C.e i.succ p) u v) ∈ C.cls ℝ
      (space * (space.d + time.T + curv) + time * (space.T + curv) + conn * conn * conn) :=
  C.matrix_real (C.algebra_J i.succ)
    (FrameAlgebra.J_mem ℝ (C.algebra_coulomb hc) (C.algebra_momentum hm) i) u v

theorem Kmat_mem (hv : C.metric.Vacuum) (hc : C.Coulomb) (u v : Fin 4) :
    (fun p => C.Kmat p u v) ∈ C.cls ℝ (space * (conn * conn)) :=
  C.matrix_real C.evm_K
    (FrameAlgebra.K_mem ℝ (C.algebra_coulomb hc) (C.algebra_vacuum hv).momentum) u v

/-! ### The current -/

/-- The source in the derivative of the temporal current. -/
def currentSource (p : M) : Mat :=
  ∑ i : Fin 3, (C.a i p - C.beta i p) • C.Jform p (C.e i.succ p)

theorem evm_H_J (p : M) : evm I p C.algebra.H_J = C.currentSource p := by
  simp only [FrameAlgebra.H_J, currentSource, frame_ev, C.algebra_J]

theorem current_split (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    (∀ p, matrix C.T (fun q => C.Jform q (C.e 0 q)) p =
      ∑ l : Fin 3, matrix (D I (C.e l.succ)) (fun q => C.Jform q (C.e l.succ q)) p +
        C.currentSource p) ∧
    (∀ (l : Fin 3) u v, (fun p => C.Jform p (C.e l.succ p) u v) ∈ C.cls C.laurent F₂) ∧
    ∀ u v, (fun p => C.currentSource p u v) ∈ C.cls C.laurent F₁ := by
  have hm := (C.algebra_vacuum hv).momentum
  refine ⟨fun p => ?_, fun l => C.matrix_laurent (C.algebra_J l.succ)
    (FrameAlgebra.J_flux C.algebra.laurent (C.algebra_coulomb hc) hm l),
    C.matrix_laurent C.evm_H_J
      (FrameAlgebra.H_J_mem C.algebra.laurent (C.algebra_coulomb hc) hm)⟩
  have h := congrArg (evm I p) (C.algebra_vacuum hv).T_J_split
  simp only [frame_ev, C.evm_H_J, C.algebra_J] at h
  exact h

/-! ### The momentum matrices -/

/-- The flux in the derivative of the divergence of `M`. -/
def momentumFlux (l : Fin 3) (p : M) : Mat :=
  matrix C.T (C.Mentry l) p + ∑ i, C.R i l p • C.Mentry i p

/-- The source in the same derivative. -/
def momentumSource (p : M) : Mat :=
  ∑ i, (C.a i p - C.beta i p) • matrix C.T (C.Mentry i) p -
    ∑ i, (∑ l, C.d (C.R i l) p l) • C.Mentry i p - ∑ i, C.T (C.beta i) p • C.Mentry i p

theorem evm_fluxM (l : Fin 3) (p : M) : evm I p (C.algebra.fluxM l) = C.momentumFlux l p := by
  simp only [FrameAlgebra.fluxM, momentumFlux, frame_ev]

theorem evm_H_M (p : M) : evm I p C.algebra.H_M = C.momentumSource p := by
  simp only [FrameAlgebra.H_M, momentumSource, frame_ev, C.val_R, C.val_β]

theorem momentum_split :
    (∀ p, matrix C.T (C.divMat C.Mentry) p =
      ∑ l : Fin 3, matrix (D I (C.e l.succ)) (C.momentumFlux l) p + C.momentumSource p) ∧
    (∀ l u v, (fun p => C.momentumFlux l p u v) ∈ C.cls C.laurent F₂) ∧
    ∀ u v, (fun p => C.momentumSource p u v) ∈ C.cls C.laurent F₁ := by
  refine ⟨fun p => ?_, fun l => C.matrix_laurent (C.evm_fluxM l)
    (C.algebra.fluxM_mem C.algebra.laurent l),
    C.matrix_laurent C.evm_H_M (C.algebra.H_M_mem C.algebra.laurent)⟩
  have h := congrArg (evm I p) C.algebra.T_M_split
  simp only [frame_ev, C.evm_H_M, C.evm_fluxM] at h
  exact h

/-! ### The first-order rotation term -/

/-- The normal derivative of `a_i e_i q` written as a source. -/
def rotationSource (p : M) : Rotation := Matrix.of fun u v =>
  ∑ i, C.T (C.a i) p * C.d (fun q => C.q q u v) p i +
    ∑ i, C.a i p * C.d (C.T fun q => C.q q u v) p i +
    C.normSqA p * C.T (fun q => C.q q u v) p +
    ∑ i, ∑ j, C.a i p * C.R i j p * C.d (fun q => C.q q u v) p j

theorem rotation_split (u v : Fin 3) :
    (∀ p, C.T (fun r => ∑ i, C.a i r * C.d (fun q => C.q q u v) r i) p =
      C.rotationSource p u v) ∧
    (fun p => C.rotationSource p u v) ∈ C.cls C.laurent F₁ := by
  have he (p : M) : ev I p (C.algebra.H_a (C.algebra.A 0 u.succ v.succ)) =
      C.rotationSource p u v := by
    simp only [FrameAlgebra.H_a, rotationSource, frame_ev, C.val_a, C.val_q, C.val_T,
      Matrix.of_apply]
    rfl
  refine ⟨fun p => ?_, C.scalar_laurent he (C.algebra.H_a_mem u.succ v.succ)⟩
  have hs : (∑ i, C.algebra.a i * C.algebra.d i (C.algebra.A 0 u.succ v.succ)).1 =
      fun r => ∑ i, C.a i r * C.d (fun q => C.q q u v) r i := funext fun r => by
    rw [← ev_apply]
    simp only [frame_ev, C.val_q]
  rw [← he, ← C.algebra.T_a_d, C.ev_T, hs]

/-! ### The product of the acceleration and the electric curvature -/

/-- The flux in the derivative of `a_i F_{0i}`. -/
def curvatureFlux (l : Fin 3) (p : M) : Mat := ∑ i : Fin 3, C.a i p • C.F l.succ i.succ p

/-- The source in the same derivative. -/
def curvatureSource (p : M) : Mat :=
  ∑ i : Fin 3, C.T (C.a i) p • C.F 0 i.succ p -
    ∑ i : Fin 3, ∑ l : Fin 3, C.d (C.a i) p l • C.F l.succ i.succ p -
    ∑ i : Fin 3, ∑ l : Fin 3, (C.a i p * C.beta l p) • C.F l.succ i.succ p -
    ∑ i, ∑ j : Fin 3, ∑ l : Fin 3, (C.a i p * C.r j p l i) • C.F j.succ l.succ p +
    ∑ i : Fin 3, ∑ j : Fin 3, (C.a i p * C.a j p) • C.F j.succ i.succ p +
    ∑ i, ∑ j : Fin 3, (C.a i p * (C.q p j i - C.k i j p)) • C.F 0 j.succ p -
    ∑ i : Fin 3, C.a i p • comm (C.A 0 p) (C.F 0 i.succ p) +
    ∑ i : Fin 3, ∑ j : Fin 3, C.a i p • comm (C.A j.succ p) (C.F j.succ i.succ p)

theorem evm_fluxF (l : Fin 3) (p : M) : evm I p (C.algebra.fluxF l) = C.curvatureFlux l p := by
  simp only [FrameAlgebra.fluxF, curvatureFlux, frame_ev]

theorem evm_H_F (p : M) : evm I p C.algebra.H_F = C.curvatureSource p := by
  simp only [FrameAlgebra.H_F, curvatureSource, frame_ev, C.val_a]

theorem curvature_split (hv : C.metric.Vacuum) :
    (∀ p, matrix C.T (fun q => ∑ i : Fin 3, C.a i q • C.F 0 i.succ q) p =
      ∑ l : Fin 3, matrix (D I (C.e l.succ)) (C.curvatureFlux l) p + C.curvatureSource p) ∧
    (∀ l u v, (fun p => C.curvatureFlux l p u v) ∈ C.cls C.laurent F₂) ∧
    ∀ u v, (fun p => C.curvatureSource p u v) ∈ C.cls C.laurent F₁ := by
  refine ⟨fun p => ?_, fun l => C.matrix_laurent (C.evm_fluxF l)
    (C.algebra.fluxF_mem C.algebra.laurent l),
    C.matrix_laurent C.evm_H_F C.algebra.H_F_mem⟩
  have h : evm I p (matD C.algebra.T (∑ i, C.algebra.a i • C.algebra.F 0 i.succ)) =
      matrix C.T (fun q => ∑ i : Fin 3, C.a i q • C.F 0 i.succ q) p := by
    rw [C.evm_T]
    exact congrArg (fun U => matrix C.T U p) (funext fun q => by simp only [frame_ev])
  rw [← h, (C.algebra_vacuum hv).T_F_split]
  simp only [frame_ev, C.evm_H_F, C.evm_fluxF]

/-! ### The cubic matrix -/

theorem T_Kmat_mem (hv : C.metric.Vacuum) (hc : C.Coulomb) (u v : Fin 4) :
    (fun p => matrix C.T C.Kmat p u v) ∈ C.cls C.laurent F₁ :=
  C.matrix_laurent (U := matD C.algebra.T C.algebra.K)
    (fun p => by simp only [frame_ev, C.evm_K])
    (FrameAlgebra.T_K_mem C.algebra.laurent (C.algebra_coulomb hc)
      (C.algebra_vacuum hv).momentum) u v

/-! ### The commutator of the normal derivative and the leaf Laplacian -/

/-- The flux in the commutator on a rotation entry. -/
def commutatorFlux (u v l : Fin 3) (p : M) : ℝ :=
  2 * ∑ j, C.k l j p * C.d (fun q => C.q q u v) p j

/-- The source in the same commutator. -/
def commutatorSource (u v : Fin 3) (p : M) : ℝ :=
  -(2 * ∑ l, ∑ j, C.beta l p * C.k l j p * C.d (fun q => C.q q u v) p j) +
    2 * ∑ i, C.a i p * C.d (C.T fun q => C.q q u v) p i +
    C.normSqK p * C.T (fun q => C.q q u v) p +
    2 * ∑ i, ∑ j, C.k i j p * C.a i p * C.d (fun q => C.q q u v) p j

theorem commutator_split (hv : C.metric.Vacuum) (u v : Fin 3) :
    (∀ p, operatorComm C.T C.lap (fun q => C.q q u v) p =
      ∑ l, C.d (C.commutatorFlux u v l) p l + C.commutatorSource u v p) ∧
    (∀ l, C.commutatorFlux u v l ∈ C.cls C.laurent F₂) ∧
    C.commutatorSource u v ∈ C.cls C.laurent F₁ := by
  have hf (l : Fin 3) (p : M) : ev I p (C.algebra.fluxC (C.algebra.A 0 u.succ v.succ) l) =
      C.commutatorFlux u v l p := by
    simp only [FrameAlgebra.fluxC, commutatorFlux, frame_ev, C.val_q, map_ofNat]
  have hs (p : M) : ev I p (C.algebra.H_C (C.algebra.A 0 u.succ v.succ)) =
      C.commutatorSource u v p := by
    simp only [FrameAlgebra.H_C, commutatorSource, frame_ev, C.val_q, C.val_T, C.ev_kk, map_ofNat]
  refine ⟨fun p => ?_, fun l => C.scalar_laurent (hf l)
    (C.algebra.fluxC_mem C.algebra.laurent l _ _),
    C.scalar_laurent hs (C.algebra.H_C_mem C.algebra.laurent _ _)⟩
  have hv := C.algebra_vacuum hv
  have h := congrArg (ev I p)
    (FrameAlgebra.T_lap_split hv.momentum hv.lap_n (C.algebra.A 0 u.succ v.succ))
  have hl : (C.algebra.lap (C.algebra.A 0 u.succ v.succ)).1 = C.lap fun q => C.q q u v :=
    funext fun q => C.ev_lap q _
  have hf' (l : Fin 3) : (C.algebra.fluxC (C.algebra.A 0 u.succ v.succ) l).1 =
      C.commutatorFlux u v l := funext (hf l)
  simp only [frame_ev, hs, hf', hl, C.val_T, C.val_q] at h
  exact h

/-! ### The differentiated lapse -/

/-- The source of the equation for the normal derivative of the lapse. -/
def lapseSource (p : M) : ℝ :=
  2 * Curvature.lapse I g t p * ∑ i : Fin 3, ∑ j : Fin 3, C.k i j p * C.F j.succ 0 p i.succ 0 +
    2 * Curvature.lapse I g t p * C.traceCubeK p -
    4 * Curvature.lapse I g t p * ∑ i, ∑ j,
      C.k i j p * (C.d (C.a j) p i - ∑ l, C.r i p l j * C.a l p + C.a i p * C.a j p) -
    2 * Curvature.lapse I g t p * ∑ i, C.a i p * (C.T (C.a i) p - ∑ j, C.R i j p * C.a j p) -
    2 * Curvature.lapse I g t p * ∑ i, ∑ j, C.k i j p * C.a i p * C.a j p

theorem lapse_source (hv : C.metric.Vacuum) :
    (∀ p, C.lap (C.T (Curvature.lapse I g t)) p = C.lapseSource p) ∧
    C.lap (C.T (Curvature.lapse I g t)) ∈ C.cls C.laurent F₂ := by
  have hF (i j : Fin 3) (p : M) : ev I p (C.algebra.F j.succ 0 i.succ 0) =
      C.F j.succ 0 p i.succ 0 := congrArg (fun U : Mat => U i.succ 0) (C.evm_F (p := p) j.succ 0)
  have hs (p : M) : ev I p C.algebra.lapseSource = C.lapseSource p := by
    simp only [FrameAlgebra.lapseSource, lapseSource, frame_ev, map_ofNat, hF, C.val_a]
    rfl
  have h (p : M) : C.lap (C.T (Curvature.lapse I g t)) p = C.lapseSource p := by
    rw [← hs, ← (C.algebra_vacuum hv).lap_T_n_source, C.ev_lap]
    rfl
  exact ⟨h, C.scalar_laurent (fun p => (hs p).trans (h p).symm) C.algebra.lapseSource_mem⟩

/-- Two spatial derivatives of `T n`. -/
theorem dd_T_lapse (j m : Fin 3) (p : M) :
    C.d (fun q => C.d (C.T (Curvature.lapse I g t)) q m) p j =
      Curvature.lapse I g t p * C.d (C.T (C.a m)) p j +
      Curvature.lapse I g t p * C.a j p * C.T (C.a m) p -
      Curvature.lapse I g t p * C.a j p * ∑ r, C.R m r p * C.a r p -
      Curvature.lapse I g t p * ∑ r, C.d (C.R m r) p j * C.a r p -
      Curvature.lapse I g t p * ∑ r, C.R m r p * C.d (C.a r) p j := by
  have h := congrArg (ev I p) (C.algebra.dd_T_n j m)
  simp only [frame_ev, C.val_a, C.val_R, C.val_T] at h
  exact h

/-- Products of tagged factors with second derivatives of `T n` are sources. -/
theorem lapse_second :
    C.cls C.laurent ((space + accel) * Family.lapse.d) ≤ C.cls C.laurent F₁ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨h, rfl⟩
  exact C.cls_laurent (C.algebra.lapse_second_le (C.algebra.value_mem _ _ h))

/-- The components `c_{jm}^l` of the bracket of two spatial frame fields. -/
def bracketEntry (j m l : Fin 3) (p : M) : ℝ := C.r j p l m - C.r m p l j

/-- The source of the commutator with a spatial derivative. -/
def spatialSource (f : M → ℝ) (m : Fin 3) (p : M) : ℝ :=
  ∑ j, ∑ l, C.d (C.bracketEntry j m l) p j * C.d f p l +
    ∑ j, ∑ l, C.bracketEntry j m l p *
      (C.d (fun q => C.d f q l) p j + C.d (fun q => C.d f q j) p l) +
    ∑ l, C.d (C.beta l) p m * C.d f p l -
    ∑ j, ∑ l, C.beta j p * C.bracketEntry j m l p * C.d f p l

theorem spatial_commutator (m : Fin 3) :
    (∀ p, C.lap (fun q => C.d (C.T (Curvature.lapse I g t)) q m) p -
      C.d (C.lap (C.T (Curvature.lapse I g t))) p m =
        C.spatialSource (C.T (Curvature.lapse I g t)) m p) ∧
    C.spatialSource (C.T (Curvature.lapse I g t)) m ∈ C.cls C.laurent F₁ := by
  have hb (j l : Fin 3) (p : M) : ev I p (C.algebra.br j m l) = C.bracketEntry j m l p := rfl
  have hb' (j l : Fin 3) : (C.algebra.br j m l).1 = C.bracketEntry j m l := rfl
  have hs (p : M) : ev I p (C.algebra.H_S (C.algebra.T C.algebra.n) m) =
      C.spatialSource (C.T (Curvature.lapse I g t)) m p := by
    simp only [FrameAlgebra.H_S, spatialSource, frame_ev, hb, hb', C.val_β]
    rfl
  refine ⟨fun p => ?_, C.scalar_laurent hs (C.algebra.H_S_mem m)⟩
  have hl : (C.algebra.lap (C.algebra.T C.algebra.n)).1 = C.lap (C.T (Curvature.lapse I g t)) :=
    funext fun q => C.ev_lap q _
  have h := congrArg (ev I p) (C.algebra.lap_d (C.algebra.T C.algebra.n) m)
  rw [hs, map_sub, C.ev_lap, C.ev_d, hl] at h
  exact h

end Curvature.Connection.Setting
