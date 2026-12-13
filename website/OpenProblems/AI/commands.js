for (const panel of document.querySelectorAll('.ai-command')) {
  const command = panel.querySelector('pre');
  const status = panel.querySelector('[role="status"]');
  panel.querySelector('button').addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(command.textContent);
      status.textContent = 'Copied. Paste into your AI chat.';
    } catch {
      const range = document.createRange();
      range.selectNodeContents(command);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      status.textContent = 'Command selected. Use your device’s Copy action.';
    }
  });
}
