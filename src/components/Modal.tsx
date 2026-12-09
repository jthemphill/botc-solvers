import { useLayoutEffect, useRef, type ComponentProps } from "react";

type Props = Omit<ComponentProps<"dialog">, "onClose"> & {
  /** Selects the control that gets the focus. The default is the first control. */
  focus?: string;
  onClose: () => void;
};

/** Shows a modal dialog while the component is mounted. */
export function Modal({ focus, onClose, ...props }: Props) {
  const dialog = useRef<HTMLDialogElement>(null);
  useLayoutEffect(() => {
    const element = dialog.current;
    element?.showModal();
    if (focus) element?.querySelector<HTMLElement>(focus)?.focus();
    return () => element?.close();
  }, [focus]);
  return <dialog ref={dialog} onCancel={onClose} {...props} />;
}
